import Gaussian.AbsoluteHeight

/-! Scalar tests form a seminorm for multiplication. -/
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
variable {x y : Qbar} {a : GalQ} {M : Mx A} {N : Mx B}

theorem difference_pow (A B : Zones L) (a : GalQ) (n : x ≠ 0) (m : ℕ) :
    difference A B a (x ^ m) = m • difference A B a x := by
  induction m with
  | zero =>
    have o : logSize 1 = 0 := by funext v; simp [logSize]
    simp [difference,o,Zones.div_zero]
  | succ m ih => rw [pow_succ,difference_mul A B a (pow_ne_zero _ n) n,ih,succ_nsmul]

theorem abs_multiple (U : L.Div) (m : ℕ) : |m • U| = m • |U| := by
  apply Subtype.ext
  funext i
  change |m • U.val i| = m • |U.val i|
  exact abs_nsmul m _

theorem height_pow (M : Mx A) (N : Mx B) (a : GalQ) (n : x ≠ 0) (m : ℕ) :
    distortion M N (x^m) (a (x^m)) = m * distortion M N x (a x) := by
  have h := distortion_abs M N a (pow_ne_zero m n)
  rw [difference_pow _ _ _ n,abs_multiple,map_nsmul,distortion_abs _ _ _ n,nsmul_eq_mul] at h
  exact mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
    (h.symm.trans (mul_left_comm ..))

theorem height_inv (M : Mx A) (N : Mx B) (a : GalQ) (n : x ≠ 0) :
    distortion M N x⁻¹ (a x⁻¹) = distortion M N x (a x) := by
  have h := distortion_abs M N a (inv_ne_zero n)
  rw [difference_inv _ _ _ n,abs_neg,distortion_abs _ _ _ n] at h
  exact mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num) h.symm

theorem height_mul (M : Mx A) (N : Mx B) (a : GalQ) (n : x ≠ 0) (k : y ≠ 0) :
    distortion M N (x*y) (a (x*y)) ≤ distortion M N x (a x) + distortion M N y (a y) := by
  have t := divisor_degree_mono (abs_add_le (difference A B a x) (difference A B a y))
  rw [← difference_mul _ _ _ n k,map_add,distortion_abs M N a (mul_ne_zero n k),
    distortion_abs M N a n,distortion_abs M N a k] at t
  rw [← mul_add] at t
  exact (mul_le_mul_iff_right₀ (show (0 : ℝ) < 2 by norm_num)).mp t

end Scalars
end ReturnComparison.Gaussian
