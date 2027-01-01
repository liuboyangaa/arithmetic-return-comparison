import Gaussian.InheritDensity

/-! Comparison with one calibrated model. Neither density nor a
condition on components, character tables or arithmetic gradings has
to be imposed on the first compact group. -/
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

theorem calibrated_density (h : W.IsWeil) (p : W.IsQuotient L ψ)
    (a : Correspondence D baseQ) (b : Correspondence (original L).datum baseQ)
    (v : DensePlaces P) : DensePlaces S :=
  inherit_density S P a b (inherit_finiteness S P a b (quotient_characters L P h p)) v

theorem calibrated_rational (h : W.IsWeil) (p : W.IsQuotient L ψ)
    (a : Correspondence D baseQ) (b : Correspondence (original L).datum baseQ)
    (o : GeneralLinearForms.Unique.Over P.γ) (v : DensePlaces P)
    (s : St_weil) (j : CentralKernel.Separated (Der B)) :
    ∃ w : A ≃ₜ* B, RationalComparison D (original L).datum (S.lift P w) := by
  obtain ⟨w,k⟩ := one_side_preserves S L P h p a b o (calibrated_density S L P h p a b v) v s j
  exact ⟨w,S.of_keeps P a b k⟩

theorem calibrated (h : W.IsWeil) (p : W.IsQuotient L ψ)
    (a : D.IsLanglands) (b : (original L).datum.IsLanglands)
    (o : GeneralLinearForms.Unique.Over P.γ) (v : DensePlaces P)
    (s : St_weil) (j : CentralKernel.Separated (Der B)) :
    ∃ w : A ≃ₜ* B, Canonical S P (ψ.comp (S.lift P w : D.Z →ₜ* (original L).datum.Z)) ψ w := by
  obtain ⟨w,c⟩ := calibrated_rational S L P h p (of_laws (a _ baseQ))
    (of_laws (b _ baseQ)) o v s j
  exact ⟨w,canonical_of_exact S P h (original_link L p).gal (original_below L p) o
    (original_hilbert L P h o p) j a b c (fun _ => rfl)⟩

theorem calibrated_mixed (h : W.IsWeil) (p : W.IsQuotient L ψ)
    {f : overField D ⊥ →* overWeil W ⊥} (t : FiniteTied D f)
    (a : D.IsLanglands) (b : (original L).datum.IsLanglands)
    (o : GeneralLinearForms.Unique.Over P.γ) (v : DensePlaces P)
    (s : St_weil) (j : CentralKernel.Separated (Der B)) :
    ∃ w : A ≃ₜ* B, Canonical S P (tiedMap t) ψ w :=
  one_side_mixed S L P h p t a b o
    (calibrated_density S L P h p (of_laws (a _ baseQ)) (of_laws (b _ baseQ)) v) v s j

end WeilDescent
end ReturnComparison.Gaussian
