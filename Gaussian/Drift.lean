import Gaussian.Packets

/-! Along powers of any motion of positive time, all the costs for
translating a label by a fixed inertia element are exponentially small.
The inverse motion is needed for the second inequality. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory Filter Topology Set
open GaussianFoundations GaussianFoundations.Crossings GaussianFoundations.Cross
open scoped Classical Pointwise ENNReal

variable {Z : Flow} {L : Lin} [World L] [Sheaves L] [Places L]
  {c : GaussianFoundations.Curve L Z} {γ : Z →ₜ* GalQ}
  {p : Nat.Primes} {x : L.Place} {t : Level GalQ} {z u : Z}
  [MovingDivisors c] [Graphs c] [GraphBoxes c] [Arith c]

theorem shift_cost (o : Over c p x) (m : z ∈ c.stab x) (k : u ∈ c.stab x)
    (q : 0 < Z.pos z) (zero : Z.pos u = 0) (γ : Z →ₜ* GalQ) (t : Level GalQ) :
    ∃ C : ℝ, ∀ n > (0 : ℕ),
      (weight c x γ t (z ^ n))⁻¹ ≤ (weight c x γ t (z ^ n * u))⁻¹ + C / Z.exp z ^ n ∧
      (weight c x γ t (z ^ n * u))⁻¹ ≤ (weight c x γ t (z ^ n))⁻¹ + C / Z.exp z ^ n := by
  by_cases h : t.q (γ u) = 1
  · refine ⟨0, fun n _ => ?_⟩
    have eq : packet γ t (z ^ n * u) = packet γ t (z ^ n) := by
      ext w
      simp [packet_mem,zero,h]
    simp [weight,eq]
  refine ⟨(weight c x γ t u)⁻¹,fun n hn => ?_⟩
  have a : 0 < Z.pos (z ^ n) := by rw [Z.pos_pow]; positivity
  have b : 0 < Z.pos (z ^ n * u) := by simpa [zero] using a
  have n₁ := packet_off γ t a.ne'
  have n₂ := packet_off γ t b.ne'
  have l := weight_mul o (pow_mem m n) k n₁ (packet_other h) n₂
  have r := weight_mul o (mul_mem (pow_mem m n) k) (inv_mem k) n₂
    (packet_other (by simpa using h)) (by simpa using n₁)
  have eq : weight c x γ t u⁻¹ = weight c x γ t u := by
    simpa [Flow.exp, zero] using weight_inv o γ t u
  constructor
  · simpa [Flow.exp,zero,eq,Real.exp_nat_mul] using r
  · simpa [Flow.exp,Real.exp_nat_mul] using l

theorem two_steps (o : Over c p x) (m : z ∈ c.stab x) (q : 0 < Z.pos z)
    (γ : Z →ₜ* GalQ) (t : Level GalQ) (n : ℕ) (hn : 0 < n) :
    (weight c x γ t (z ^ (n+1)))⁻¹ ≤ (weight c x γ t (z ^ 1))⁻¹ +
      (weight c x γ t (z ^ n))⁻¹ / Z.exp z ∧
    (weight c x γ t (z ^ 1))⁻¹ ≤ (weight c x γ t (z ^ (n+1)))⁻¹ +
      (weight c x γ t (z ^ n))⁻¹ / Z.exp z := by
  have a : 0 < Z.pos (z ^ n) := by rw [Z.pos_pow]; positivity
  have b : 0 < Z.pos (z * z ^ n) := by rw [Z.pos_mul]; exact add_pos q a
  have n₁ := packet_off γ t a.ne'
  have n₂ := packet_off γ t b.ne'
  have n₃ := packet_off γ t q.ne'
  rw [pow_succ',pow_one]
  refine ⟨weight_mul o m (pow_mem m n) n₃ n₁ n₂,?_⟩
  have r := weight_mul o (mul_mem m (pow_mem m n)) (inv_mem (pow_mem m n)) n₂
    (packet_off γ t (by rw [Z.pos_inv]; exact neg_ne_zero.mpr a.ne')) (by simpa using n₃)
  rw [mul_inv_cancel_right,Z.exp_mul] at r
  rw [← weight_inv o γ t (z ^ n)]
  simpa only [mul_inv_rev,div_eq_mul_inv,mul_left_comm,mul_comm,mul_assoc] using r

end ReturnComparison.Gaussian
