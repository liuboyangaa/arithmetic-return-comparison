import Gaussian.SignedReading
import Gaussian.SplitTests

/-! Convert discrepancies of complete clopens into a lower bound
for a single global divisor distance. Only the positive rows of
the prime being tested are used. -/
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

open AbelianMotives.BaseExistence₄

theorem separated_bound {t : Test} (b : GalQ) (sp : SplitsTest x t)
    {c : ℝ} (lo : ∀ u v, logSize x u ≠ logSize x v →
      c ≤ |logSize x u - logSize x v|)
    (e : Same (A.primes.div t.p) (C.primes.div t.p))
    (h : ∀ᵐ v, 0 < A.primes.ord t.p v →
      signed V v = logSize x (mark A t.p v) * A.primes.ord t.p v)
    (k : ∀ᵐ v, 0 < C.primes.ord t.p v →
      signed W v = logSize (b x) (mark C t.p v) * C.primes.ord t.p v) :
    c * shortfall (t.div A) ((t.move b⁻¹).div C) ≤ ddeg |V - W| := by
  have i : 0 ≤ t.div A := A.div_nonneg (simple_oneOn _ t.loc) (oneOn_nonneg _ _)
  have j : 0 ≤ (t.move b⁻¹).div C :=
    C.div_nonneg (simple_oneOn _ (t.move b⁻¹).loc) (oneOn_nonneg _ _)
  have p := (same_iff (A.primes.div_nonneg _) (C.primes.div_nonneg _)).mp e
  rw [integral_price i j,← integral_const_mul,signed_distance]
  apply integral_mono_ae
  · exact ((integrable_order _).sub ((integrable_order _).inf
      (integrable_order _))).const_mul _
  · exact ((integrable_signed _).sub (integrable_signed _)).abs
  filter_upwards [p,h,k,cut_eq A _ t.loc,cut_eq C t.p (t.move b⁻¹).loc] with v r s q l m
  change c * (cut A t.p t.B v - min (cut A t.p t.B v) (cut C t.p (t.move b⁻¹).B v)) ≤ _
  change A.primes.ord t.p v = C.primes.ord t.p v at r
  rw [l,m]
  have a : 0 ≤ A.primes.ord t.p v := order_nonneg _ _
  by_cases y : v ∈ mark A t.p ⁻¹' t.B
  · rw [indicator_of_mem y]
    by_cases z : v ∈ mark C t.p ⁻¹' (t.move b⁻¹).B
    · rw [indicator_of_mem z,← r,min_self,sub_self,mul_zero]
      exact abs_nonneg _
    rw [indicator_of_notMem z,min_eq_right a,sub_zero]
    rcases a.eq_or_lt with d | d
    · rw [← d,mul_zero]
      exact abs_nonneg _
    have g := lo _ _ (sp _ (b⁻¹ • mark C t.p v) (mark_prime A _ _) (mark_prime C _ _) y z)
    rw [s d,q (r ▸ d),← r,← sub_mul,abs_mul,abs_of_nonneg a]
    exact mul_le_mul_of_nonneg_right g a
  · rw [indicator_of_notMem y,min_eq_left (indicator_nonneg
      (fun w _ => order_nonneg (C.primes.div t.p) w) v),sub_self,mul_zero]
    exact abs_nonneg _

end Independent
end ReturnComparison.Gaussian
