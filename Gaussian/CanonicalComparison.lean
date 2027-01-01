import Gaussian.TowerExtension

/-! An exact comparison includes existence, the orbit on each
single field, and extension over all fields with the same time. -/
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

structure Canonical (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
    (φ : D.Z →ₜ* W.W) (φ' : D'.Z →ₜ* W.W) (w : A ≃ₜ* B) : Prop where
  exact : ∀ z, φ' (S.lift T w z) = φ z
  labels : ∀ (E : Type) [Field E] [NumberField E] (α : E →+* Qb)
      (n : ℕ) (ρ : D'.Z → LocalLanglandsTheory.Mat n) (Y : RamanujanSelberg.RealIsobaricSum E),
    D'.Attached α ρ Y ↔ D.Attached α (ρ ∘ S.lift T w) Y
  orbit : ∀ (E : Type) [Field E] [NumberField E] (α : E →+* Qb)
      (u : fieldGroup D α ≃ₜ* fieldGroup D' α),
    ExactOn φ φ' u ∧ FieldLabels T u ↔
      ∃ y, φ' y = 1 ∧ ∀ z : fieldGroup D α, (u z).val = y * S.lift T w z.val * y⁻¹
  extension : ∀ (E : Type) [Field E] [NumberField E] (α : E →+* Qb)
      (u : fieldGroup D α ≃ₜ* fieldGroup D' α), ExactOn φ φ' u → FieldLabels T u →
    ∃ v : A ≃ₜ* B, GlobalLift φ φ' u (S.lift T v) ∧ AllLabels D D' (S.lift T v)

theorem canonical_of_exact (h : W.IsWeil) (t : ∀ z, W.gal (φ' z) = D'.gal z)
    (l : KilledBelow D' φ') (o : GeneralLinearForms.Unique.Over T.γ)
    (b : Hilbert B) (j : CentralKernel.Separated (Der B))
    (k : D.IsLanglands) (k' : D'.IsLanglands)
    (c : RationalComparison D D' (S.lift T w)) (p : ∀ z, φ' (S.lift T w z) = φ z) :
    Canonical S T φ φ' w :=
  ⟨p,fun E _ _ α _ _ _ => c.same_attached (of_laws (k E α)) (of_laws (k' E α)),
    fun E _ _ α _ => field_orbit T h t l o b j (k E α) (k' E α) c p,
    fun E _ _ α _ => extends_with_time S T h t l o b j (k E α) (k' E α) c p⟩

end WeilDescent

end ReturnComparison.Gaussian
