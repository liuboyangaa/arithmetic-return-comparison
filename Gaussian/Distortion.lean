import Gaussian.ScalarGrowth
import Gaussian.NullHeight

/-! Compare any two original matrix models on a fixed world.
The operators need not commute across models. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Lin.Sub
open GaussianFoundations.Places
open GaussianFoundations.Motives (ordAt HasOrder ae_ordAt ordAt_add ordAt_inf eq_of_ae_place continuous_ordAt)
open ShtukaTheory ShtukaTheory.ModelOverPrimes
open Filter MeasureTheory Topology
open scoped ENNReal
namespace Scalars
variable {L : Lin} [World L] {A B : Zones L} {f g : L.Map Unit Unit} {U V : L.Div}

theorem log_inv (x : Qbar) : logSize x⁻¹ = (-1 : ℝ) • logSize x := by
  funext v
  simp [logSize,Real.log_inv]

theorem div_inv {x : Qbar} (n : x ≠ 0) : A.div (logSize x⁻¹) = -A.div (logSize x) := by
  have e : logSize x⁻¹ = 0 - logSize x := by simp [log_inv]
  have z : AlgebraicPrime.Simple (0 : AlgebraicPrime → ℝ) :=
    ⟨AlgebraicPrime.locConst_const 0,∅,fun _ _ => rfl⟩
  rw [e,A.div_sub z (log_simple n),A.div_zero,zero_sub]

theorem scalar_measures (M : Mx A) {x : Qbar} (n : x ≠ 0) :
    Measures (M.op (scalar x)) (M.op (scalar x⁻¹)) (A.div (logSize x)) := by
  have a : (scalar x).Admissible := ⟨_,scalar_size n⟩
  have b : (scalar x⁻¹).Admissible := ⟨_,scalar_size (inv_ne_zero n)⟩
  have r : scalar 1 = 1 := by funext D; simp [scalar]
  refine ⟨?_,?_,M.mor (scalar_size n),?_⟩
  · rw [← M.op_mul b a,scalar_mul,inv_mul_cancel₀ n,r,M.op_one]
  · rw [← M.op_mul a b,scalar_mul,mul_inv_cancel₀ n,r,M.op_one]
  · simp only [← div_inv n]
    exact M.mor (scalar_size (inv_ne_zero n))

def distortion (M : Mx A) (N : Mx B) (x y : Qbar) :=
  ht (M.op (scalar x) * N.op (scalar y⁻¹)).graph

theorem distortion_eq (M : Mx A) (N : Mx B) {x y : Qbar} (n : x ≠ 0) (k : y ≠ 0) :
    distortion M N x y = ddeg ((A.div (logSize x) - B.div (logSize y)) ⊔ 0) :=
  ratio_height (scalar_measures M n) (scalar_measures N k)

end Scalars
end ReturnComparison.Gaussian
