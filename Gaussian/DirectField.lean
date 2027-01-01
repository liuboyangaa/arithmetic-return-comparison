import Gaussian.SingleField
import Gaussian.WeilHilbert
import Gaussian.SeparationCriterion

/-! Single-field uniqueness with no reference group and no
comparison hypothesis for any other field. -/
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
open GeneralLinearForms.Unique (Over Types Lifts)
variable (L : Langlands) (P : Parameters.Clock (original L).datum B) {ψ : L.Z →ₜ* W.W}

theorem direct_single_field (h : W.IsWeil) (p : W.IsQuotient L ψ)
    (o : GeneralLinearForms.Unique.Over P.γ) (s : CentralKernel.Separated (Der B))
    {a b : fieldGroup D i ≃ₜ* fieldGroup (original L).datum i}
    (k : D.Laws i) (k' : (original L).datum.Laws i)
    (t₁ : ExactOn φ ψ a) (t₂ : ExactOn φ ψ b)
    (m : FieldLabels P a) (n : FieldLabels P b) :
    ∃ y : (original L).datum.Z, ψ y = 1 ∧ ∀ z, (b z).val = y * (a z).val * y⁻¹ :=
  single_field_unique P h (original_link L p).gal (original_below L p)
    o (original_hilbert L P h o p) s k k' t₁ t₂ m n

theorem direct_kernel (h : W.IsWeil) (p : W.IsQuotient L ψ) (o : GeneralLinearForms.Unique.Over P.γ)
    {z : L.Z} : ψ z = 1 ↔ (P.f z).1 = 1 ∧ (P.f z).2 ∈ Der B :=
  kernel_iff P o h (original_link L p).gal (original_below L p)

end WeilDescent
end ReturnComparison.Gaussian
