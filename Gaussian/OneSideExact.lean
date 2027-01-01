import Gaussian.AutomaticOnto

/-! All compact group conditions except density are now carried by
the original Weil quotient side. The first projection may be given
only through its rank-one support in a cofinal tower. -/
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

theorem one_side_exact (h : W.IsWeil) (p : W.IsQuotient L ψ)
    (l : ∀ z, W.gal (φ z) = D.gal z)
    (r : ∃ᶠ n in atTop, RankOne D (original L).datum φ ψ (towerAt n))
    (a : D.IsLanglands) (b : (original L).datum.IsLanglands)
    (o : GeneralLinearForms.Unique.Over P.γ) (u : DensePlaces S) (v : DensePlaces P)
    (s : St_weil) (j : CentralKernel.Separated (Der B)) :
    ∃ w : A ≃ₜ* B, Canonical S P φ ψ w := by
  obtain ⟨w,k⟩ := one_side_preserves S L P h p (of_laws (a _ baseQ))
    (of_laws (b _ baseQ)) o u v s j
  have c := S.of_keeps P (of_laws (a _ baseQ)) (of_laws (b _ baseQ)) k
  have l' : ∀ z, W.gal (ψ z) = (original L).datum.gal z := (original_link L p).gal
  have J : ∃ᶠ n in atTop, Correspondence D (towerAt n) ∧
      Correspondence (original L).datum (towerAt n) ∧
      RankOne D (original L).datum φ ψ (towerAt n) :=
    r.mono fun _ m => ⟨of_laws (a _ _),of_laws (b _ _),m⟩
  have q := automatic_onto h p.onto l l' c J
  obtain ⟨g,_,C,f⟩ := correct_projection h q l l' c J
  have y : adjust (S.lift P w) g = S.lift P (adjust w (S.f g).2) := by
    ext x
    rw [adjust_apply,lift_adjust]
  rw [y] at C f
  exact ⟨_,canonical_of_exact S P h l' (original_below L p) o
    (original_hilbert L P h o p) j a b C f⟩

theorem one_side_mixed (h : W.IsWeil) (p : W.IsQuotient L ψ)
    {f : overField D ⊥ →* overWeil W ⊥} (t : FiniteTied D f)
    (a : D.IsLanglands) (b : (original L).datum.IsLanglands)
    (o : GeneralLinearForms.Unique.Over P.γ) (u : DensePlaces S) (v : DensePlaces P)
    (s : St_weil) (j : CentralKernel.Separated (Der B)) :
    ∃ w : A ≃ₜ* B, Canonical S P (tiedMap t) ψ w :=
  one_side_exact S L P h p (tiedMap_gal t)
    (Eventually.of_forall (fun n => mixed_rank h (original_link L p) (tiedMap_gal t)
      (of_laws (a _ (towerAt n))) (of_laws (b _ (towerAt n)))
        (tied_support t (GaussianFoundations.Motives.Fields.layer n)))).frequently a b o u v s j

end WeilDescent
end ReturnComparison.Gaussian
