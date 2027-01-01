import Gaussian.Pointwise

/-! Reciprocal bounds from the contact product law. At large powers
the cost of translating between two labels tends to zero. Multiplying
by each cell mass before summing avoids an a priori lower bound on
those masses. -/
noncomputable section
namespace ReturnComparison.Gaussian
open Filter Topology

theorem reciprocal_squeeze {B : Type} {I : Finset B} {A E : ℝ}
    (m : ℕ → B → ℝ) (d : ℕ → ℝ) (big : 1 < E)
    (mass : ∀ n > 0, ∑ i ∈ I, m n i = A)
    (pos : ∀ n > 0, ∀ i ∈ I, 0 < m n i)
    (cost : ∀ i ∈ I, ∃ C : ℝ, ∀ n > 0,
      d n ≤ (m n i)⁻¹ + C / E^n ∧ (m n i)⁻¹ ≤ d n + C / E^n) :
    Tendsto (fun n => d n * A) atTop (𝓝 (I.card : ℝ)) := by
  classical
  choose! C hC using cost
  obtain ⟨D,hD⟩ := (I.finite_toSet.image C).bddAbove
  have dec : Tendsto (fun n : ℕ => D / E ^ n * A) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_atTop_of_one_lt big).const_div_atTop D).mul_const A
  have ep : 0 < E := zero_lt_one.trans big
  have bound (n : ℕ) (p : 0 < n) (i) (u : i ∈ I) :
      1 - D / E^n * m n i ≤ d n * m n i ∧ d n * m n i ≤ 1 + D / E^n * m n i := by
    obtain ⟨a,b⟩ := hC i u n p
    have q := pos n p i u
    have l := mul_le_mul_of_nonneg_right a q.le
    have r := mul_le_mul_of_nonneg_right b q.le
    have z := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (show C i ≤ D from hD ⟨i,u,rfl⟩) (pow_pos ep n).le) q.le
    rw [add_mul,inv_mul_cancel₀ q.ne'] at l r
    constructor <;> linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n => I.card - D / E^n * A) (h := fun n => I.card + D / E^n * A)
    (by simpa using (tendsto_const_nhds (x := (I.card : ℝ))).sub dec)
    (by simpa using (tendsto_const_nhds (x := (I.card : ℝ))).add dec) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n p
    simpa only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,
      ← Finset.mul_sum,mass n p] using Finset.sum_le_sum fun i u => (bound n p i u).1
  · filter_upwards [eventually_gt_atTop 0] with n p
    simpa only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,
      ← Finset.mul_sum,mass n p] using Finset.sum_le_sum fun i u => (bound n p i u).2

/-- Compare the next power to the current one and also recover the
original cell by multiplying the next power by the inverse power. -/
theorem reciprocal_bounds {d : ℕ → ℝ} {A E r : ℝ} (nA : 0 ≤ A)
    (lim : Tendsto (fun n => d n * A) atTop (𝓝 r))
    (step : ∀ n > 0, d (n+1) ≤ d 1 + d n / E ∧ d 1 ≤ d (n+1) + d n / E)
    (m : ℝ) (p : 0 < m) (e : d 1 = m⁻¹) :
    (1 - E⁻¹) * m * r ≤ A ∧ A ≤ (1 + E⁻¹) * m * r := by
  have tail : Tendsto (fun n => d (n+1) * A) atTop (𝓝 r) := lim.comp (tendsto_add_atTop_nat 1)
  have a : r ≤ d 1 * A + r / E := by
    apply le_of_tendsto_of_tendsto tail (tendsto_const_nhds.add (lim.div_const E))
    filter_upwards [eventually_gt_atTop 0] with n hn
    simpa only [add_mul,div_mul_eq_mul_div] using
      mul_le_mul_of_nonneg_right (step n hn).1 nA
  have b : d 1 * A ≤ r + r / E := by
    apply ge_of_tendsto (tail.add (lim.div_const E))
    filter_upwards [eventually_gt_atTop 0] with n hn
    simpa only [add_mul,div_mul_eq_mul_div] using
      mul_le_mul_of_nonneg_right (step n hn).2 nA
  replace a := mul_le_mul_of_nonneg_left a p.le
  replace b := mul_le_mul_of_nonneg_left b p.le
  rw [e,mul_add,mul_inv_cancel_left₀ p.ne',div_eq_mul_inv] at a b
  constructor <;> linarith

end ReturnComparison.Gaussian
