import Gaussian.ValuationRatios

/-! The gap is simultaneous over every pair of places. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory ShtukaTheory.ModelOverPrimes Set Filter Topology
namespace Independent
open Scalars
variable {x y : Qbar} {u v : AlgebraicPrime}

theorem isolated_values (n : x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ u v, logSize x u ≠ logSize x v →
      c ≤ |logSize x u - logSize x v| := by
  obtain ⟨b,l⟩ := ((differences_finite n).image fun r => |r|⁻¹).bddAbove
  refine ⟨(max b 1)⁻¹,inv_pos.mpr (lt_of_lt_of_le one_pos (le_max_right ..)),fun u v d => ?_⟩
  have k : |logSize x u - logSize x v|⁻¹ ≤ b := l ⟨_,mem_range_self (u,v),rfl⟩
  exact (inv_le_comm₀ (lt_of_lt_of_le one_pos (le_max_right ..))
    (abs_pos.mpr (sub_ne_zero.mpr d))).mpr (k.trans (le_max_left ..))

end Independent
end ReturnComparison.Gaussian
