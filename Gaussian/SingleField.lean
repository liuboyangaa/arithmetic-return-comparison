import Gaussian.FieldAutomorphism

/-! A pair of maps over one field. The source need not have a
specified splitting and neither map has to extend globally. -/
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

variable {e v : fieldGroup D i ≃ₜ* fieldGroup D' i}
    {f : D.Z ≃ₜ* D'.Z} {w : A ≃ₜ* B}

def ExactOn (φ : D.Z →ₜ* W.W) (φ' : D'.Z →ₜ* W.W)
    (e : fieldGroup D i ≃ₜ* fieldGroup D' i) : Prop :=
  ∀ z, φ' (e z).val = φ z.val

theorem single_field_unique (h : W.IsWeil)
    (t : ∀ z, W.gal (φ' z) = D'.gal z) (l : KilledBelow D' φ')
    (o : GeneralLinearForms.Unique.Over T.γ)
    (b : Hilbert B) (j : CentralKernel.Separated (Der B))
    (k : D.Laws i) (k' : D'.Laws i)
    (t₁ : ExactOn φ φ' e) (t₂ : ExactOn φ φ' v)
    (m : FieldLabels T e) (n : FieldLabels T v) :
    ∃ y, φ' y = 1 ∧ ∀ z, (v z).val = y * (e z).val * y⁻¹ := by
  let a := e.symm.trans v
  have u (z) : a (e z) = v z := by simp [a]
  have r (x) : φ' (a x).val = φ' x.val := by
    obtain ⟨z,rfl⟩ := e.surjective x
    rw [u,t₂ z,t₁ z]
  have q (x) : IsConj (atCompact T i x) (atCompact T i (a x)) := by
    obtain ⟨z,rfl⟩ := e.surjective x
    rw [u]
    exact field_classes T k k' m n z
  obtain ⟨d,s,w⟩ := field_inner_one T o b j t l r q
  refine ⟨sec T d,derived_kernel T o h t s,fun z => ?_⟩
  rw [← u,w]

open GeneralLinearForms.MainStatements₂ (Langlands)
theorem quotient_single_field (L : Langlands) (P : Parameters.Clock (original L).datum B)
    {ψ : L.Z →ₜ* W.W} (h : W.IsWeil) (p : W.IsQuotient L ψ)
    (r : Reference P) (s : CentralKernel.Separated (Der B))
    {a b : fieldGroup D i ≃ₜ* fieldGroup (original L).datum i}
    (k : D.Laws i) (k' : (original L).datum.Laws i)
    (t₁ : ExactOn φ ψ a) (t₂ : ExactOn φ ψ b)
    (m : FieldLabels P a) (n : FieldLabels P b) :
    ∃ y : (original L).datum.Z, ψ y = 1 ∧ ∀ z, (b z).val = y * (a z).val * y⁻¹ := by
  obtain ⟨o,b'⟩ := reference_supplies P r s
  exact single_field_unique P h (original_link L p).gal (original_below L p)
    o b' s k k' t₁ t₂ m n

end WeilDescent

end ReturnComparison.Gaussian
