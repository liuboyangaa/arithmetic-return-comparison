import Gaussian.Probabilities

/-! On every Borel set, the relative error is bounded by p^(-j)
against the original return probability, at the original point.
Both constants are independent of ramification and of all levels. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory Set Filter
open GaussianFoundations GaussianFoundations.Crossings GaussianFoundations.Cross
open GaussianFoundations.Motives.Conductors (Matches)
open scoped Classical ENNReal

variable {μ ν : Measure GalQ} {δ : ℝ}

theorem block_le_real [IsFiniteMeasure μ] [IsFiniteMeasure ν] {a b : ℝ}
    (pa : 0 ≤ a) (pb : 0 ≤ b)
    (k : ∀ (t : Level GalQ) (y : t.Q), a * μ.real (block t y) ≤ b * ν.real (block t y))
    (U : Set GalQ) : a * μ.real U ≤ b * ν.real U := by
  have m := μ.smul_finite (ENNReal.ofReal_ne_top (r := a))
  have n := ν.smul_finite (ENNReal.ofReal_ne_top (r := b))
  have r (S : Set GalQ) : (ENNReal.ofReal a • μ) S ≤ (ENNReal.ofReal b • ν) S ↔
      a * μ.real S ≤ b * ν.real S := by
    rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _),
      Measure.smul_apply, Measure.smul_apply,smul_eq_mul,smul_eq_mul,ENNReal.toReal_mul,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal pa,ENNReal.toReal_ofReal pb]
    rfl
  have h : ENNReal.ofReal a • μ ≤ ENNReal.ofReal b • ν :=
    block_le fun t y => (r _).mpr (k t y)
  exact (r U).mp (h U)

def Commensurate (δ : ℝ) (μ ν : Measure GalQ) : Prop :=
  ∀ U : Set GalQ, (1-δ) * μ.real U ≤ ν.real U ∧ ν.real U ≤ (1+δ) * μ.real U

theorem measure_class [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (b : δ < 1) (k : Commensurate δ μ ν) : μ ≪ ν ∧ ν ≪ μ := by
  constructor
  · apply Measure.AbsolutelyContinuous.mk
    intro A _ z
    have a := (k A).1
    rw [((measureReal_eq_zero_iff (measure_ne_top _ _)).mpr z)] at a
    refine (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm ?_ ENNReal.toReal_nonneg)
    exact nonpos_of_mul_nonpos_right a (sub_pos.mpr b)
  · apply Measure.AbsolutelyContinuous.mk
    intro A _ z
    have a := (k A).2
    rw [(measureReal_eq_zero_iff (measure_ne_top _ _)).mpr z,mul_zero] at a
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm a ENNReal.toReal_nonneg)

theorem complement_bound [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (k : Commensurate δ μ ν) {U : Set GalQ} (m : MeasurableSet U) :
    |μ.real U - ν.real U| ≤ δ / 2 := by
  obtain ⟨a,b⟩ := k U
  obtain ⟨c,d⟩ := k Uᶜ
  have n : μ.real univ = 1 := by simp [Measure.real]
  have l : ν.real univ = 1 := by simp [Measure.real]
  rw [measureReal_compl m,measureReal_compl m,n,l] at c d
  rw [abs_le]
  constructor <;> linarith

variable {Z : Flow} {L : Lin} [World L] [Sheaves L] [Places L]
  {c : GaussianFoundations.Curve L Z} {γ : Z →ₜ* GalQ} {v : AlgebraicPrime}
  {p : Nat.Primes} {x : L.Place} {j : ℕ}
  [MovingDivisors c] [Graphs c] [GraphBoxes c]

theorem ae_return_data (h : Matches γ c) {f : L.Place → AlgebraicPrime}
    (r : ∀ᵐ x ∂curveLaw c p, Realizes γ c x p (f x)) :
    ∀ᵐ x ∂curveLaw c p, ReturnData γ c x p (f x) := by
  have := Zeros.riemann Main.riemann
  have := arith h.arithmetic
  rw [curveLaw,ae_withDensity_iff (measurable_ord c p).ennreal_ofReal] at r ⊢
  have all : ∀ᵐ x, ∀ l : ℕ, 0 < l →
      (c.κ x).real (level Z (l * Real.log p)) = Real.log p * c.ord p x := by
    apply ae_all_iff.mpr
    intro l
    by_cases q : 0 < l
    · exact (level_eq c p q.ne').mono fun _ k _ => k
    · exact Eventually.of_forall fun _ k => (q k).elim
  filter_upwards [ae_over c p,r,all] with x o k u n
  exact ⟨k n,o (ENNReal.ofReal_pos.mp (pos_of_ne_zero n)),u⟩

theorem relative_bound [Arith c] (d : ReturnData γ c x p v) (n : 0 < j) :
    Commensurate (((p : ℝ)^j)⁻¹) (returnLaw γ c x p j) (sliceKernel j v) := by
  have hp := d.exactAt.2.choose
  have := return_prob d n
  have b : ((p : ℝ)^j)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (one_lt_pow₀ (one_lt_two.trans_le (two_le p)) n.ne')
  rw [kernel_eq j hp]
  intro U
  have l := block_le_real (μ := returnLaw γ c x p j) (ν := cosetLaw hp j)
    (sub_nonneg.mpr b.le) (zero_le_one' ℝ) (fun t y => by
      rw [one_mul]
      exact (return_cell_bounds hp d n t y).1) U
  have r := block_le_real (μ := cosetLaw hp j) (ν := returnLaw γ c x p j)
    (zero_le_one' ℝ) (show 0 ≤ 1 + ((p : ℝ)^j)⁻¹ by positivity) (fun t y => by
      rw [one_mul]
      exact (return_cell_bounds hp d n t y).2) U
  simpa using And.intro l r

/-- All positive returns, every Borel test, one common full-measure set
on the original space of Gaussian places. -/
def PointBounds (γ : Z →ₜ* GalQ) (c : GaussianFoundations.Curve L Z)
    [MovingDivisors c] [Graphs c] [GraphBoxes c] (x : L.Place)
    (p : Nat.Primes) (v : AlgebraicPrime) : Prop :=
  ∀ j > (0 : ℕ),
    let R := returnLaw γ c x p j
    let H := sliceKernel j v
    IsProbabilityMeasure R ∧ Commensurate (((p : ℝ)^j)⁻¹) R H ∧
    (R ≪ H ∧ H ≪ R) ∧ ∀ U, MeasurableSet U → |R.real U - H.real U| ≤ ((p : ℝ)^j)⁻¹ / 2

theorem point_bounds [Arith c] (d : ReturnData γ c x p v) :
    PointBounds γ c x p v := by
  intro j n
  have pr := return_prob d n
  have ph : IsProbabilityMeasure (sliceKernel j v) := by
    rw [kernel_eq j d.exactAt.2.choose]
    infer_instance
  have k := relative_bound d n
  have b : ((p : ℝ)^j)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (one_lt_pow₀ (one_lt_two.trans_le (two_le p)) n.ne')
  exact ⟨pr,k,measure_class b k,fun _ => complement_bound k⟩

theorem gaussian_measured (h : Matches γ c) (p : Nat.Primes) :
    ∃ f : L.Place → AlgebraicPrime,
      MeasurePreserving f (curveLaw c p) (AlgebraicPrime.lawAt p) ∧ (∀ x, (f x).p = p) ∧
      ∀ᵐ x ∂curveLaw c p, Realizes γ c x p (f x) ∧ PointBounds γ c x p (f x) := by
  have := Zeros.riemann Main.riemann
  have := arith h.arithmetic
  obtain ⟨f,m,k,r⟩ := recovered_law h p
  exact ⟨f,m,k,(ae_return_data h r).mono fun _ d => ⟨d.exactAt,point_bounds d⟩⟩

end ReturnComparison.Gaussian
