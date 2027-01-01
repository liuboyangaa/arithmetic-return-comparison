import Comparison
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! Uniqueness of the atomic wave from its translated tail.
Modulate by the frequency being tested and sample at a step avoiding
aliasing with that frequency. The index type need not be finite. -/

set_option autoImplicit false
namespace ReturnComparison
open Finset Filter Topology
noncomputable section

def waveMean (z : ℂ) (n : ℕ) : ℂ :=
  (n : ℝ)⁻¹ • ∑ k ∈ range n, z^k

theorem waveMean_bound (z : ℂ) (h : ‖z‖ = 1) (n : ℕ) : ‖waveMean z n‖ ≤ 1 := by
  by_cases hn : n = 0
  · simp [waveMean,hn]
  have pos : 0 < (n:ℝ) := by positivity
  rw [waveMean, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr pos)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : 0 ≤ (n:ℝ)⁻¹)).trans ?_
  simp [norm_pow, h, inv_mul_cancel₀ pos.ne']

theorem waveMean_zero (z : ℂ) (h : ‖z‖ = 1) (ne : z ≠ 1) :
    Tendsto (waveMean z) atTop (𝓝 0) := by
  apply squeeze_zero_norm (a := fun n : ℕ => (n:ℝ)⁻¹ * (2/‖z-1‖))
  · intro n
    rw [waveMean, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹),
        geom_sum_eq ne, norm_div]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    exact (norm_sub_le _ _).trans (by rw [norm_pow, h, one_pow, norm_one]; norm_num)
  · simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (2 / ‖z-1‖)

variable {ι : Type}

/-- Filtering a single atom. The phases are already divided by the phase
of the target, so that the target is the unique stationary frequency. -/
theorem atomic_limit (a z : ι → ℂ) (i : ι)
    (unit : ∀ j, ‖z j‖ = 1) (only : ∀ j, z j = 1 ↔ j = i)
    (absSum : Summable (fun j => ‖a j‖)) :
    Tendsto (fun n : ℕ => (n:ℝ)⁻¹ • ∑ k ∈ range n, ∑' j, a j * z j ^ k)
      atTop (𝓝 (a i)) := by
  classical
  let v := fun (n : ℕ) j => a j * waveMean (z j) n
  let g := fun j => if j = i then a j else 0
  have limit (j : ι) : Tendsto (fun n => v n j) atTop (𝓝 (g j)) := by
    by_cases hj : j = i
    · have one : Tendsto (waveMean (z j)) atTop (𝓝 1) := by
        have hh : Tendsto (fun _ : ℕ => (1:ℂ)) atTop (𝓝 1) := tendsto_const_nhds
        unfold waveMean
        simpa only [(only j).mpr hj, one_pow] using hh.cesaro_smul
      simpa [v, g, hj] using one.const_mul (a j)
    · simpa [v, g, hj] using
        (waveMean_zero _ (unit j) (mt (only j).mp hj)).const_mul (a j)
  have bound (n : ℕ) (j : ι) : ‖v n j‖ ≤ ‖a j‖ := by
    rw [show v n j = _ from rfl, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (waveMean_bound _ (unit j) n)
  have h := tendsto_tsum_of_dominated_convergence (f := v) (g := g) absSum limit
    (Eventually.of_forall bound)
  have last : ∑' j, g j = a i := tsum_ite_eq i a
  rw [last] at h
  have sm (k : ℕ) : Summable (fun j => a j * z j ^ k) :=
    absSum.of_norm_bounded (by intro j; simp [norm_pow, unit])
  have e (n : ℕ) : ∑' j, v n j = (n:ℝ)⁻¹ • ∑ k ∈ range n, ∑' j, a j * z j ^ k := by
    change ∑' j, a j * ((n:ℝ)⁻¹ • ∑ k ∈ range n, z j^k) = _
    simp_rw [mul_smul_comm, Finset.mul_sum]
    simp_rw [Complex.real_smul]
    rw [tsum_mul_left, Summable.tsum_finsetSum (fun k _ => sm k)]
  exact h.congr' (Eventually.of_forall e)

theorem spectral_atom (a z : ι → ℂ) (i : ι)
    (unit : ∀ j, ‖z j‖ = 1) (only : ∀ j, z j = 1 ↔ j = i)
    (absSum : Summable (fun j => ‖a j‖))
    (tail : Tendsto (fun n : ℕ => ∑' j, a j * z j ^ n) atTop (𝓝 0)) :
    a i = 0 :=
  tendsto_nhds_unique (atomic_limit a z i unit only absSum) tail.cesaro_smul

/-- Apply to the weighted difference of the two translated trace formulas.
The test function and sampling step may depend on the target atom. -/
theorem spectral_comparison (m n : ι → ℝ)
    (test : ∀ i : ι, ∃ b z : ι → ℂ, b i ≠ 0 ∧ (∀ j, ‖z j‖ = 1) ∧
      (∀ j, z j = 1 ↔ j = i) ∧
      Summable (fun j => ‖((m j:ℂ) - n j) * b j‖) ∧
      Tendsto (fun k : ℕ => ∑' j, (((m j:ℂ) - n j) * b j) * z j ^ k) atTop (𝓝 0)) :
    m = n := by
  ext i
  obtain ⟨b,z,bi,u,o,h,t⟩ := test i
  have d := spectral_atom (fun j => ((m j:ℂ) - n j)*b j) z i u o h t
  exact Complex.ofReal_injective (sub_eq_zero.mp ((mul_eq_zero.mp d).resolve_right bi))

/-- Pullback of both energy formulas to a single normalized list of
Fourier modes, after taking the dual on the Gaussian side. -/
theorem cost_comparison (m n a : ι → ℝ) (eq : m = n) (w μ ν H K : ℝ)
    (left : 2*(H - (w-μ)*ν) = ∑' i, m i * a i)
    (right : 2*(K - (w-μ)*ν) = ∑' i, n i * a i) : H = K := by
  rw [eq] at left
  linarith

/-- Energy determines the separated modification pairing. -/
def fourCosts {P : Type} [Add P] (h : P → ℝ) (a b c : P) :=
  h (a+b) + h (a+c) - h (a+b+c) - h a

theorem prior_cancels {P : Type} [Add P] (μ ν h E : P → ℝ) (w : ℝ)
    (u : ∀ x y, μ (x+y) = μ x + μ y) (v : ∀ x y, ν (x+y) = ν x + ν y)
    (a b c : P)
    (cost : ∀ x ∈ ({a, a+b, a+c, a+b+c} : Set P), h x = (w-μ x)*ν x + E x) :
    fourCosts h a b c = μ b * ν c + ν b * μ c + fourCosts E a b c := by
  unfold fourCosts
  rw [cost (a+b) (by simp), cost (a+c) (by simp), cost (a+b+c) (by simp), cost a (by simp)]
  simp only [u, v]
  ring

/-- The two smoothed explicit formulas, after shifting and modulation.
The common term can include all prime powers, or all but finitely many
Euler factors. No spectral equality is part of the input. -/
structure TailData (m n : ι → ℝ) (i : ι) where
  b : ι → ℂ
  z : ι → ℂ
  hit : b i ≠ 0
  unit : ∀ j, ‖z j‖ = 1
  only : ∀ j, z j = 1 ↔ j = i
  absSum : Summable (fun j => ‖((m j:ℂ) - n j) * b j‖)
  common : ℕ → ℂ
  u : ℕ → ℂ
  v : ℕ → ℂ
  left : ∀ k : ℕ, HasSum (fun j => (m j:ℂ) * b j * z j ^ k) (common k - u k)
  right : ∀ k : ℕ, HasSum (fun j => (n j:ℂ) * b j * z j ^ k) (common k - v k)
  C : ℝ
  r : ℝ
  rpos : 0 ≤ r
  rlt : r < 1
  bound : ∀ k, ‖v k‖ + ‖u k‖ ≤ C*r^k

theorem match_waves (m n : ι → ℝ) (tests : ∀ i, Nonempty (TailData m n i)) :
    m = n := by
  apply spectral_comparison
  intro i
  obtain ⟨D⟩ := tests i
  refine ⟨D.b,D.z,D.hit,D.unit,D.only,D.absSum,?_⟩
  apply squeeze_zero_norm (a := fun k => D.C * D.r ^ k)
  · intro k
    simp_rw [sub_mul]
    rw [((D.left k).sub (D.right k)).tsum_eq,
        show D.common k - D.u k - (D.common k - D.v k) = D.v k - D.u k by ring]
    exact (norm_sub_le _ _).trans (D.bound k)
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one D.rpos D.rlt).const_mul D.C

/-- Finite energy is transferred along with the value. A divergent
series is never interpreted as a zero cost. -/
structure CostLaw (m a : ι → ℝ) (w μ ν : ℝ) where
  regular : Prop
  value : ℝ
  fin : Summable (fun i => m i * a i) → regular
  sum : regular → HasSum (fun i => m i * a i) (2 * (value - (w-μ)*ν))

theorem regular_and_cost {m n a : ι → ℝ} {w μ ν : ℝ}
    (A : CostLaw m a w μ ν) (B : CostLaw n a w μ ν) (eq : m = n) :
    (A.regular ↔ B.regular) ∧ (A.regular → A.value = B.value) := by
  subst n
  have reg : A.regular ↔ B.regular :=
    ⟨fun h => B.fin (A.sum h).summable, fun h => A.fin (B.sum h).summable⟩
  exact ⟨reg,fun h => cost_comparison _ _ _ rfl w μ ν _ _
    (A.sum h).tsum_eq.symm (B.sum (reg.mp h)).tsum_eq.symm⟩

/-- At a fixed width only the four profiles being tested must be regular.
No formula outside the chosen range of widths is required. -/
theorem modification_pairing {P : Type} [Add P] {m n : ι → ℝ}
    (eq : m = n) (a b c : P) (h k : P → ℝ) (w : ℝ) (μ ν : P → ℝ)
    (tests : ∀ x ∈ ({a, a+b, a+c, a+b+c} : Set P), ∃ r : ι → ℝ,
      HasSum (fun i => m i * r i) (2 * (h x - (w-μ x)*ν x)) ∧
      HasSum (fun i => n i * r i) (2 * (k x - (w-μ x)*ν x))) :
    fourCosts h a b c = fourCosts k a b c := by
  have e (x : P) (hx : x ∈ ({a, a+b, a+c, a+b+c} : Set P)) : h x = k x := by
    obtain ⟨r, left, right⟩ := tests x hx
    exact cost_comparison _ _ r eq w _ _ _ _ left.tsum_eq.symm right.tsum_eq.symm
  unfold fourCosts
  rw [e a (by simp), e (a+b) (by simp), e (a+c) (by simp), e (a+b+c) (by simp)]

/-- The inverse matrix on the tensor side is the transpose of the
dual matrix in the Gaussian transform. -/
theorem norm_transpose {d : Type} [Fintype d] (P : d → d → ℂ) :
    (∑ i, ∑ j, ‖P j i‖^2) = ∑ i, ∑ j, ‖P i j‖^2 :=
  Finset.sum_comm

end
end ReturnComparison
