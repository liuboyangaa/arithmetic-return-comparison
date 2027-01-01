import Gaussian.StableHeights

/-! A degree-zero divisor and a homogeneous seminorm on the
multiplicative group of nonzero algebraic numbers. -/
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

def difference (A B : Zones L) (a : GalQ) (x : Qbar) : L.Div :=
  A.div (logSize x) - B.div (logSize (a x))

theorem equal_degree (A B : Zones L) (a : GalQ) (n : x ≠ 0) :
    ddeg (difference A B a x) = 0 := by
  have e : logSize (a x) = logSize x ∘ relabel (fun _ => a⁻¹) := by
    funext v
    rfl
  rw [difference,map_sub,A.divisorDegree_div (log_simple n),
    B.divisorDegree_div (log_simple ((map_ne_zero_iff a a.injective).mpr n)),e]
  exact sub_eq_zero.mpr (relabel_integral (fun _ => a⁻¹) (log_simple n)).symm

theorem difference_mul (A B : Zones L) (a : GalQ) (n : x ≠ 0) (k : y ≠ 0) :
    difference A B a (x*y) = difference A B a x + difference A B a y := by
  have e (Z : Zones L) {r s : Qbar} (h : r ≠ 0) (l : s ≠ 0) :
      Z.div (logSize (r*s)) = Z.div (logSize r) + Z.div (logSize s) := by
    have b : logSize (r*s) = logSize r + logSize s := by
      funext v
      simp [logSize,Real.log_mul (v.abs.pos h).ne' (v.abs.pos l).ne']
    rw [b,Z.div_add (log_simple h) (log_simple l)]
  simp only [difference,map_mul,e A n k,e B ((map_ne_zero_iff a a.injective).mpr n)
    ((map_ne_zero_iff a a.injective).mpr k)]
  abel

theorem difference_inv (A B : Zones L) (a : GalQ) (n : x ≠ 0) :
    difference A B a x⁻¹ = -difference A B a x := by
  rw [difference,difference,map_inv₀,div_inv n,div_inv ((map_ne_zero_iff a a.injective).mpr n),
    neg_sub_neg,neg_sub]

theorem distortion_abs (M : Mx A) (N : Mx B) (a : GalQ) (n : x ≠ 0) :
    ddeg |difference A B a x| = 2 * distortion M N x (a x) := by
  have m := congrArg ddeg (abs_add_eq_two_nsmul_posPart (difference A B a x))
  rw [map_add,equal_degree A B a n,add_zero,two_smul,map_add,← two_mul] at m
  rw [distortion_eq M N n ((map_ne_zero_iff a a.injective).mpr n)]
  exact m

end Scalars
end ReturnComparison.Gaussian
