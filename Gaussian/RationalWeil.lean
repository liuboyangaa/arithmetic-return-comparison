import Gaussian.UniformCorrection

/-! Rational correspondence at Q suffices even for a prescribed
projection when its local Artin classes have cofinal lift support. -/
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

theorem rational_over_weil (h : W.IsWeil) (p : W.IsQuotient L ψ)
    (l : ∀ z, W.gal (φ z) = D.gal z)
    (m : ∃ᶠ n in atTop, LiftSupport D φ (towerAt n))
    (a : Correspondence D baseQ) (b : Correspondence (original L).datum baseQ)
    (o : GeneralLinearForms.Unique.Over P.γ) (v : DensePlaces P)
    (s : St_weil) (j : CentralKernel.Separated (Der B)) :
    QuotientFacts S φ ∧ ∃ w : A ≃ₜ* B, RationalComparison D (original L).datum (S.lift P w) ∧
      ∀ z, ψ (S.lift P w z) = φ z := by
  obtain ⟨w,C⟩ := calibrated_rational S L P h p a b o v s j
  have r := original_link L p
  obtain ⟨g,_,c,q⟩ := correct_uniform (D' := (original L).datum) h p.onto l r.gal C
    (m.mono fun _ t => uniform_rank (D' := (original L).datum) h r l r.gal t (linked_lifts h r _))
  have y : adjust (S.lift P w) g = S.lift P (adjust w (S.f g).2) := by
    ext x
    rw [adjust_apply,lift_adjust]
  rw [y] at c q
  have u := (inherit_all S P a b (quotient_characters L P h p) v o).2.2.2
  exact ⟨recover_projection S L P h p l u q,_,c,q⟩

end WeilDescent
end ReturnComparison.Gaussian
