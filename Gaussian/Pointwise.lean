import Gaussian.Conditional
import Mathlib.Topology.ClopenBox

/-! Exact separation of two questions. The distribution conditional on
the reconstructed place is known. Pointwise equality holds precisely
when the normalized finite tests read only that place. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory Set TopologicalSpace
open GaussianFoundations GaussianFoundations.Crossings GaussianFoundations.Cross
open GaussianFoundations.Motives.Conductors (Matches)
open scoped Classical ENNReal

variable {Z : Flow} {L : Lin} [World L] [Sheaves L] [Places L]
  {c : GaussianFoundations.Curve L Z} {γ : Z →ₜ* GalQ}
  [MovingDivisors c] [Graphs c] [GraphBoxes c] {f : L.Place → AlgebraicPrime}
  {j : ℕ} {p : Nat.Primes} {U : Set GalQ}

def LocalUniform (γ : Z →ₜ* GalQ) (c : GaussianFoundations.Curve L Z)
    [MovingDivisors c] [Graphs c] [GraphBoxes c] (f : L.Place → AlgebraicPrime)
    (p : Nat.Primes) (j : ℕ) : Prop :=
  ∀ᵐ x ∂curveLaw c p, (atDegree (c.κ x) p j).map γ =
    ENNReal.ofReal (Real.log p * c.ord p x) • sliceKernel j (f x)

def ReadsPlace (γ : Z →ₜ* GalQ) (c : GaussianFoundations.Curve L Z)
    [MovingDivisors c] [Graphs c] [GraphBoxes c] (f : L.Place → AlgebraicPrime)
    (p : Nat.Primes) (j : ℕ) (U : Set GalQ) : Prop :=
  ∃ g : AlgebraicPrime → ℝ≥0∞, Measurable g ∧ ∀ᵐ x ∂curveLaw c p,
    c.κ x (crossingPart γ p j U) = ENNReal.ofReal (Real.log p * c.ord p x) * g (f x)

theorem local_apply (x : L.Place) (γ : Z →ₜ* GalQ) (c : GaussianFoundations.Curve L Z)
    [MovingDivisors c] [Graphs c] [GraphBoxes c] (p : Nat.Primes) (j : ℕ)
    (m : MeasurableSet U) :
    ((atDegree (c.κ x) p j).map γ) U = c.κ x (crossingPart γ p j U) := by
  have me : Measurable γ := γ.continuous.measurable
  rw [Measure.map_apply me m,atDegree,Motives.Conductors.slice,Measure.restrict_apply (me m)]
  rfl

theorem part_zero (h : Matches γ c) (p : Nat.Primes) (n : 0 < j) (U : Set GalQ) :
    ∀ᵐ x, ENNReal.ofReal (c.ord p x) = 0 → c.κ x (crossingPart γ p j U) = 0 := by
  have := Zeros.riemann Main.riemann
  have := arith h.arithmetic
  filter_upwards [c.isLocal,level_eq c p n.ne'] with x loc e z
  apply measure_inter_null_of_null_right
  apply (measureReal_eq_zero_iff
    (loc.radon.level (mul_pos (Nat.cast_pos.mpr n) (log_pos p)).ne')).mp
  rw [e,le_antisymm (ENNReal.ofReal_eq_zero.mp z) (ord_nonneg c p x),mul_zero]

theorem read_eq (h : Matches γ c) (n : 0 < j) (m : MeasurableSet U)
    (mf : MeasurePreserving f (curveLaw c p) (AlgebraicPrime.lawAt p))
    (r : ∀ᵐ x ∂curveLaw c p, Realizes γ c x p (f x)) (a : ReadsPlace γ c f p j U) :
    ∀ᵐ x ∂curveLaw c p, c.κ x (crossingPart γ p j U) =
      ENNReal.ofReal (Real.log p * c.ord p x) * sliceKernel j (f x) U := by
  obtain ⟨g,mg,eq⟩ := a
  have d : g =ᵐ[AlgebraicPrime.lawAt p] fun w => sliceKernel j w U := by
    apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite mg (measurable_kernel j m)
    intro B b _
    apply (ENNReal.mul_right_inj (by simpa using log_pos p) ENNReal.ofReal_ne_top).mp
    rw [← conditional_law h n mf.measurable r m b,← mf.map_eq,← lintegral_indicator b,
      lintegral_map (mg.indicator b) mf.measurable, ← lintegral_indicator (mf.measurable b),
      curveLaw,lintegral_withDensity_eq_lintegral_mul _
        (measurable_ord c p).ennreal_ofReal (show Measurable (fun x => B.indicator g (f x)) from
          (mg.indicator b).comp mf.measurable),
      ← lintegral_const_mul' _ _ (by simp)]
    rw [curveLaw,ae_withDensity_iff (measurable_ord c p).ennreal_ofReal] at eq
    refine lintegral_congr_ae ?_
    filter_upwards [eq,part_zero h p n U] with x k z
    by_cases b₁ : ENNReal.ofReal (c.ord p x) = 0
    · by_cases b₂ : f x ∈ B <;> simp [b₁,b₂,z b₁]
    · by_cases b₂ : f x ∈ B <;> simp [b₂,k b₁,ENNReal.ofReal_mul (log_pos p).le,mul_assoc]
  filter_upwards [eq,mf.quasiMeasurePreserving.ae d] with x k l
  exact k.trans (congrArg (_ * ·) l)

theorem block_clopen (t : Level GalQ) (b : t.Q) : IsClopen (block t b) := by
  refine ⟨isOpen_compl_iff.mp ?_, t.fibre b⟩
  rw [isOpen_iff_forall_mem_open]
  exact fun x hx => ⟨_,fun y hy e => hx (Eq.trans (Eq.symm hy) e),t.fibre (t.q x),rfl⟩

theorem pointwise_iff (h : Matches γ c) (n : 0 < j)
    (mf : MeasurePreserving f (curveLaw c p) (AlgebraicPrime.lawAt p))
    (r : ∀ᵐ x ∂curveLaw c p, Realizes γ c x p (f x)) :
    LocalUniform γ c f p j ↔
      ∀ (t : Level GalQ) (b : t.Q), ReadsPlace γ c f p j (block t b) := by
  constructor
  · intro eq t b
    have m : MeasurableSet (block t b) := (t.fibre b).measurableSet
    refine ⟨_,measurable_kernel j m,?_⟩
    filter_upwards [eq] with x e
    rw [← local_apply x γ c p j m,e,Measure.smul_apply,smul_eq_mul]
  · intro reads
    have : Countable (Clopens GalQ) := Clopens.countable_iff_secondCountable.mpr inferInstance
    have tests (U : Clopens GalQ) : ∀ᵐ x ∂curveLaw c p,
        (∃ (t : Level GalQ) (b : t.Q), (U : Set GalQ) = block t b) →
        ((atDegree (c.κ x) p j).map γ) U =
          (ENNReal.ofReal (Real.log p * c.ord p x) • sliceKernel j (f x)) U := by
      by_cases e : ∃ (t : Level GalQ) (b : t.Q), (U : Set GalQ) = block t b
      · obtain ⟨t,b,k⟩ := e
        have m : MeasurableSet (block t b) := (t.fibre b).measurableSet
        filter_upwards [read_eq h n m mf r (reads t b)] with x l _
        rw [k,local_apply x γ c p j m,Measure.smul_apply,smul_eq_mul,l]
      · exact Filter.Eventually.of_forall fun _ k => (e k).elim
    filter_upwards [ae_all_iff.mpr tests] with x all
    have : IsFiniteMeasure (atDegree (c.κ x) p j) :=
      ⟨by rw [atDegree,Motives.Conductors.slice,Measure.restrict_apply_univ]
          exact lt_top_iff_ne_top.mpr
            ((c.radon_κ x).level (mul_pos (Nat.cast_pos.mpr n) (log_pos p)).ne')⟩
    exact level_ext fun t b => all ⟨_,block_clopen t b⟩ ⟨t,b,rfl⟩

end ReturnComparison.Gaussian
