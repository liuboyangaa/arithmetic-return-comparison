import Gaussian.CyclicCosets

noncomputable section
namespace ReturnComparison.Gaussian
namespace CyclicLift
open GeneralLinearForms.Unique GaussianFoundations Function Set Filter Topology
open LocalLanglandsTheory NumberField
open Parameters Spectrum WeilDescent WeilDescent.Native Twisted
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
    {D D' : LocalLanglandsTheory.Datum} {A B : Cpt}
    (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
    {Z Z' : Type} [Group Z] [Group Z'] {H : Subgroup Z} {H' : Subgroup Z'}
    {V : Subgroup GQ} {γ : Z →* GQ} {δ : Z' →* GQ}

variable [TopologicalSpace Z] {f g : Z → ℂ}

theorem term_conj (a : IsCharacterOn₂ H f) (b : IsCharacterOn₂ H g) {x y : Z} (h : x ∈ H) :
    clipped H f (x⁻¹ * y * x) * g (x⁻¹ * y * x) = clipped H f y * g y := by
  by_cases d : y ∈ H
  · rw [clipped_on (H.mul_mem (H.mul_mem (H.inv_mem h) d) h),clipped_on d,
      TwinP.conj a h d,TwinP.conj b h d]
  · simp [clipped,H.mul_mem_cancel_right h,H.mul_mem_cancel_left (H.inv_mem h),d]

theorem change_out (a : IsCharacterOn₂ H f) (b : IsCharacterOn₂ H g) (y : Z)
    {x : Z} {j : Z ⧸ H} (h : QuotientGroup.mk x = j) :
    clipped H f (Twisted.branch j y) * g (Twisted.branch j y) =
      clipped H f (x⁻¹ * y * x) * g (x⁻¹ * y * x) := by
  have v : x⁻¹ * j.out ∈ H := QuotientGroup.eq.mp (h.trans j.out_eq.symm)
  simpa [Twisted.branch,mul_assoc] using term_conj a b (y := x⁻¹*y*x) v

variable [TopologicalSpace Z'] {π : Z →ₜ* GQ} {ρ : Z' →ₜ* GQ}

omit [TopologicalSpace Z] in
theorem sum_at [Fintype (Z ⧸ H)] [Fintype (Z' ⧸ H')] (e : Z ⧸ H ≃ Z' ⧸ H')
    (t : Z ⧸ H → Z') (r : ∀ j, QuotientGroup.mk (t j) = e j)
    {ψ : GQ → ℂ} (a : IsCharacterOn₂ H' (ψ ∘ ρ)) {u : Z' → ℂ}
    (b : IsCharacterOn₂ H' u) (y : Z') :
    total H' ρ ψ u y =
      ∑ j, clipped H' (ψ ∘ ρ) ((t j)⁻¹ * y * t j) * u ((t j)⁻¹ * y * t j) := by
  unfold total
  apply Eq.symm
  exact Fintype.sum_equiv e _ _ fun j => (change_out a b _ (r j)).symm

end CyclicLift
end ReturnComparison.Gaussian
