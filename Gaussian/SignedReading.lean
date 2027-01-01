import Gaussian.SignedDistance
import Gaussian.ScalarProfile

/-! Recover a signed simple reading at a positive row using the
actual effective-order evaluation twice. -/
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

theorem positive_at (A : Zones Ω) (d : Bool) (n : x ≠ 0) (p : Nat.Primes) :
    ∀ᵐ v, 0 < A.primes.ord p v →
      order (A.div (profile d x) ⊔ 0) v =
        max (logSize x (mark A p v)) 0 * A.primes.ord p v := by
  rw [← Scalars.div_pos _ (simple_profile d n)]
  have s := simple_pos (simple_profile d n)
  have e := ae_hasOrder (A.D.div_nonneg (rationalPrimeOfIndex p))
  rw [A.div_rpOf_eq_primes_div] at e
  filter_upwards [ae_hasOrder (A.div_nonneg s le_sup_right),e] with v k h l
  have r : logSize x (mark A p v) = profile d x (mark A p v) := by
    simp [profile,mark_prime,p.property.ne_zero]
  rw [r]
  apply k.unique
  apply A.hasOrder_div_prime_mul (ω := (rationalPrimeOfIndex p,v)) _ l s le_sup_right
  rw [A.div_rpOf_eq_primes_div]
  exact h

theorem signed_at (A : Zones Ω) (d : Bool) (n : x ≠ 0) (p : Nat.Primes) :
    ∀ᵐ v, 0 < A.primes.ord p v →
      signed (A.div (profile d x)) v = logSize x (mark A p v) * A.primes.ord p v := by
  filter_upwards [positive_at A d n p,positive_at A d (inv_ne_zero n) p] with v h k l
  rw [signed,← div_profile_inv A d n,h l,k l,← sub_mul]
  have e : logSize x⁻¹ (mark A p v) = -logSize x (mark A p v) := by
    simp [logSize,Real.log_inv]
  rw [e]
  exact congrArg (· * A.primes.ord p v) (posPart_sub_negPart _)

end Independent
end ReturnComparison.Gaussian
