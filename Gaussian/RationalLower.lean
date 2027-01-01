import Gaussian.ScalarProfile
import Gaussian.ComparePrices

/-! A rational discrepancy is detected uniformly in either
height by a scalar fixed by every Galois relabelling. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Places
open GaussianFoundations.Motives (ae_hasOrder)
open GaussianFoundations.Large (Same)
open ShtukaTheory ShtukaTheory.ModelOverPrimes Set Filter Topology MeasureTheory
namespace Independent
open Scalars
variable {Ω : Lin} [World Ω] [Sheaves Ω] [Places Ω] {A C : Zones Ω}
    {V W : Ω.Div} {x : Qbar} {p : Nat.Primes}

theorem positive_probe (d : Bool) {t : ℝ}
    (h : logSize x ⊔ 0 = t • oneOver p) : profile d x ⊔ 0 = t • oneOver p := by
  funext v
  change max (profile d x v) 0 = _
  unfold profile
  split
  · exact congrFun h _
  · rename_i k
    have e : v.p = 0 := of_not_not (fun r => k (Or.inr r))
    simp [oneOver,e,Ne.symm p.property.ne_zero]

omit [Sheaves Ω] [Places Ω] in
theorem positive_le_full (V W : Ω.Div) :
    ddeg |(V ⊔ 0) - (W ⊔ 0)| ≤ ddeg |V - W| := by
  apply divisor_degree_mono
  intro i
  simp
  grind

omit [Sheaves Ω] [Places Ω] in
theorem rational_lower (A C : Zones Ω) (n : x ≠ 0) (d : Bool) {t : ℝ}
    (l : 0 < t) (h : logSize x ⊔ 0 = t • oneOver p) :
    t * (2 * shortfall (A.primes.div p) (C.primes.div p)) ≤
      ddeg |A.div (profile d x) - C.div (profile d x)| := by
  refine le_trans ?_ (positive_le_full _ _)
  rw [← Scalars.div_pos A (simple_profile d n),← Scalars.div_pos C (simple_profile d n),
    positive_probe d h,A.div_smul _ (simple_over p),C.div_smul _ (simple_over p)]
  have o : |t • A.primes.div p - t • C.primes.div p| =
      t • |A.primes.div p - C.primes.div p| := by
    ext
    simp [← mul_sub,abs_of_pos l]
  change _ ≤ ddeg |t • A.primes.div p - t • C.primes.div p|
  rw [o,map_smul,smul_eq_mul,twice_shortfall
    ((A.primes.divisorDegree_div p).trans (C.primes.divisorDegree_div p).symm)]

end Independent
end ReturnComparison.Gaussian
