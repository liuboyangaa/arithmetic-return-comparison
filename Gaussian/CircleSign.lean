import Gaussian.LocalSigns

/-! An injective circle character has exponent plus or minus one. -/
noncomputable section
namespace ReturnComparison.Gaussian
open QuaternionForms QuaternionForms.Spin
open GaussianFoundations.Lie Function Topology Set
namespace LocalRigidity
variable {p : Nat.Primes} {W : Type} [Group W] [TopologicalSpace W]
 [TotallyDisconnectedSpace W]

open Real

theorem circle_exponent {u : Circle →* Circle} (i : Injective u) (c : Continuous u) :
    (∀ z, u z = z) ∨ (∀ z, u z = z⁻¹) := by
  obtain ⟨m,h⟩ := Factors.circle_char u c
  have n : m ≠ 0 := by
    rintro rfl
    have k : (-1 : Circle) = 1 := i (by rw [h,zpow_zero,map_one])
    have l := congrArg (fun z : Circle => (z : ℂ)) k
    norm_num at l
  have b : (m : ℝ) ≠ 0 := by exact_mod_cast n
  have t : Circle.exp (2 * π / (m : ℝ)) = 1 := by
    apply i
    rw [h,← Circle.exp_zsmul,zsmul_eq_mul,mul_div_cancel₀ _ b,Circle.exp_two_pi,map_one]
  obtain ⟨k,l⟩ := Circle.exp_eq_one.mp t
  have a : (m : ℝ) * k = 1 := by
    apply mul_right_cancel₀ (show (2 * π : ℝ) ≠ 0 by positivity)
    rw [mul_assoc,← l,mul_div_cancel₀ _ b,one_mul]
  have e : m*k = 1 := by exact_mod_cast a
  have r : IsUnit m := ⟨⟨m,k,e,(mul_comm ..).trans e⟩,rfl⟩
  rcases Int.isUnit_iff.mp r with q | q
  · exact .inl fun z => by rw [h,q,zpow_one]
  · exact .inr fun z => by rw [h,q,zpow_neg_one]

end LocalRigidity
end ReturnComparison.Gaussian
