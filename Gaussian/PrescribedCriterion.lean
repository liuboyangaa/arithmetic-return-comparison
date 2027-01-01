import Gaussian.MixedWithKernel

/-! Raw quotient application. The first splitting is obtained from
the original record. It carries no a priori Frobenius, connectedness
or component conditions. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GeneralLinearForms.Unique (Cpt Der Hilbert pre IsOpenNormal)
open GaussianFoundations
open GaussianFoundations.Motives (GalQ)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open LocalLanglandsTheory NumberField Function
open Parameters Realization OpenGroups
variable {W : Candidate} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
    {D D' : LocalLanglandsTheory.Datum} {A B : Cpt}
    (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
    {φ : D.Z →ₜ* W.W} {φ' : D'.Z →ₜ* W.W}

open GaussianFoundations.Zeros (URep)
open scoped Classical

open GeneralLinearForms.MainStatements₂ (Langlands)
open GeneralLinearForms.Unique (Types St_weil)
open Filter
variable (L : Langlands) (P : Parameters.Clock (original L).datum B)
    {ψ : L.Z →ₜ* W.W}

theorem from_original (M : Langlands) [SecondCountableTopology M.Z]
    {χ : M.Z →ₜ* W.W} (h : W.IsWeil)
    (n : W.IsQuotient M χ) (p : W.IsQuotient L ψ)
    (a : (original M).datum.IsLanglands) (b : (original L).datum.IsLanglands)
    (o : GeneralLinearForms.Unique.Over P.γ) (v : DensePlaces P)
    (s : St_weil) (j : CentralKernel.Separated (Der B)) :
    ∃ (A : Cpt) (R : Parameters.Clock (original M).datum A) (w : A ≃ₜ* B),
      Canonical R P χ ψ w ∧ QuotientFacts R χ := by
  obtain ⟨A,R,_⟩ := quotient_clock M h n
  obtain ⟨w,t⟩ := calibrated_quotients L P M R h n p a b o v s j
  have r := (inherit_all R P (of_laws (a _ baseQ)) (of_laws (b _ baseQ))
    (quotient_characters L P h p) v o).2.2.2
  exact ⟨A,R,w,t,recover_projection R L P h p (original_link M n).gal r t.exact⟩

theorem compare_prescribed (h : W.IsWeil) (p : W.IsQuotient L ψ)
    (l : ∀ z, W.gal (φ z) = D.gal z)
    (a : D.IsLanglands) (b : (original L).datum.IsLanglands)
    (o : GeneralLinearForms.Unique.Over P.γ) (v : DensePlaces P)
    (s : St_weil) (j : CentralKernel.Separated (Der B)) :
    (∃ᶠ n in atTop, RankOne D (original L).datum φ ψ (towerAt n)) ↔
      QuotientFacts S φ ∧ ∃ w : A ≃ₜ* B, Canonical S P φ ψ w := by
  have r := (inherit_all S P (of_laws (a _ baseQ)) (of_laws (b _ baseQ))
    (quotient_characters L P h p) v o).2.2.2
  constructor
  · intro z
    obtain ⟨w,c⟩ := one_side_exact S L P h p l z a b o
      (calibrated_density S L P h p (of_laws (a _ baseQ)) (of_laws (b _ baseQ)) v) v s j
    exact ⟨recover_projection S L P h p l r c.exact,w,c⟩
  · rintro ⟨_,w,c⟩
    refine (Eventually.of_forall fun n => ?_).frequently
    exact necessary h l (original_link L p).gal S.open_map (a _ baseQ) (b _ baseQ)
      (of_laws (a _ (towerAt n))) (of_laws (b _ (towerAt n))) (e := S.lift P w)
        c.exact (fun _ _ _ => (c.labels _ baseQ _ _ _).mp)

end WeilDescent
end ReturnComparison.Gaussian
