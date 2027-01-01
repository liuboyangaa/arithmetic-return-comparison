import Gaussian.DetectSheet

/-! Quantitative isolation of a single summand by changing its sign.
This estimate does not refer to a topology or to representations. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GeneralLinearForms.Unique GaussianFoundations Function Set Filter Topology
open LocalLanglandsTheory
open scoped Classical
namespace Twisted
variable {Z Γ : Type} [Group Z] [TopologicalSpace Z]
    [Group Γ] [TopologicalSpace Γ] {H : Subgroup Z} {V : Subgroup Γ}
    {f g : Z → ℂ} {x y : Z}

theorem one_term {I : Type} [Fintype I] (a : I) (p q r t : I → ℂ)
    (b : ∀ i, ‖t i‖ ≤ 1) (d : ‖t a‖ = 1)
    (k : ∀ i, t i = (if i = a then -1 else 1) * r i)
    (u : ∑ i, r i * p i = 0) (v : ∑ i, t i * q i = 0) :
    2 * ‖p a‖ ≤ ∑ i, ‖p i - q i‖ := by
  have e : ∑ i, t i * (p i - q i) = 2 * t a * p a := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,v,sub_zero,← sub_zero (∑ i, t i * p i),← u,
      ← Finset.sum_sub_distrib,Finset.sum_eq_single a]
    · rw [k];simp;ring
    · intro i _ n
      rw [k i]; simp [n]
    · simp
  calc
    _ = ‖∑ i, t i * (p i - q i)‖ := by rw [e];simp [d]
    _ ≤ _ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      by rw [norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) (b i))

end Twisted
end ReturnComparison.Gaussian
