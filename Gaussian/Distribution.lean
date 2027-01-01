import Gaussian.Weights

/-! The decoded law of the original crossing measure in every positive
degree. This compares the distribution on prolongations of p and does
not replace each conditional measure on the group by a Haar measure. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory Set
open GaussianFoundations GaussianFoundations.Crossings GaussianFoundations.Cross
open GaussianFoundations.Motives.Conductors (Matches)
open scoped Classical ENNReal

variable {Z : Flow} {L : Lin} [World L] [Sheaves L] [Places L]
  {c : GaussianFoundations.Curve L Z} {γ : Z →ₜ* GalQ}
  [MovingDivisors c] [Graphs c] [GraphBoxes c] {p : Nat.Primes} {j : ℕ}
  {f : L.Place → AlgebraicPrime}

theorem curve_probability (h : Matches γ c) (p : Nat.Primes) :
    IsProbabilityMeasure (curveLaw c p) := by
  have := Zeros.riemann Main.riemann
  have := arith h.arithmetic
  constructor
  rw [curveLaw,withDensity_apply _ .univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_ord c p)
      (Filter.Eventually.of_forall (ord_nonneg c p)),integral_ord,ENNReal.ofReal_one]

theorem degree_law (h : Matches γ c) (n : 0 < j) (mf : Measurable f)
    (m : ∀ᵐ x ∂curveLaw c p, Realizes γ c x p (f x)) (a : GalQ) :
    ENNReal.ofReal (Real.log p) • (curveLaw c p).map (fun x => a • f x) =
      (atDegree c.κTotal p j).map (fun z => decode p j (a * γ z * a⁻¹)) := by
  have := Zeros.riemann Main.riemann
  have := arith h.arithmetic
  have me : Measurable fun x => a • f x := mf.const_smul a
  have md : Measurable (fun z => decode p j (a * γ z * a⁻¹)) :=
    (decode_measurable p n).comp ((measurable_const.mul γ.continuous.measurable).mul_const _)
  rw [curveLaw, ae_withDensity_iff (measurable_ord c p).ennreal_ofReal] at m
  ext U mu
  rw [Measure.smul_apply,Measure.map_apply me mu,Measure.map_apply md mu,
    atDegree,Motives.Conductors.slice,Measure.restrict_apply (md mu),
    total_apply c ((md mu).inter (measurableSet_level _)),
    curveLaw,withDensity_apply _ (me mu), ← lintegral_indicator (me mu),
    smul_eq_mul, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr_ae ?_
  filter_upwards [level_eq c p n.ne',m,c.isLocal] with x mass ok loc
  by_cases b : ENNReal.ofReal (c.ord p x) = 0
  · have zero : c.κ x (level Z (j * Real.log p)) = 0 := by
      apply (measureReal_eq_zero_iff
        (loc.radon.level (mul_pos (Nat.cast_pos.mpr n) (log_pos p)).ne')).mp
      rw [mass, le_antisymm (ENNReal.ofReal_eq_zero.mp b) (ord_nonneg c p x),mul_zero]
    rw [measure_inter_null_of_null_right _ zero]
    by_cases k : a • f x ∈ U <;> simp [k,b]
  · rw [decoded_mass n (ok b) loc mass a U]
    by_cases k : a • f x ∈ U <;> simp [k,ENNReal.ofReal_mul (log_pos p).le]

theorem mark_invariant (h : Matches γ c) (mf : Measurable f)
    (m : ∀ᵐ x ∂curveLaw c p, Realizes γ c x p (f x)) (a : GalQ) :
    (curveLaw c p).map (fun x => a • f x) = (curveLaw c p).map f := by
  obtain ⟨b,rfl⟩ := matches_onto h a
  have e : ENNReal.ofReal (Real.log p) • (curveLaw c p).map f =
      (atDegree c.κTotal p 1).map (fun z => decode p 1 (γ z)) := by
    simpa using degree_law h one_pos mf m 1
  have me : Measurable (fun z => decode p 1 (γ z)) := (decode_measurable p one_pos).comp γ.continuous.measurable
  rw [atDegree,Motives.Conductors.slice, ← c.crosses_total.conj b,
    Measure.restrict_map (by fun_prop) (measurableSet_level _),
    Measure.map_map me (by fun_prop)] at e
  have eq : ENNReal.ofReal (Real.log p) • (curveLaw c p).map (fun x => γ b • f x) =
      ENNReal.ofReal (Real.log p) • (curveLaw c p).map f := by
    rw [degree_law h one_pos mf m (γ b),e,atDegree,Motives.Conductors.slice]
    congr 1
    · funext z
      simp
    · congr 1
      ext
      simp [level]
  ext U
  exact (ENNReal.mul_right_inj (by simpa using log_pos p) ENNReal.ofReal_ne_top).mp
    (congrArg (fun μ : Measure AlgebraicPrime => μ U) eq)

open ShtukaTheory.ModelOverPrimes

/-- Invariance determines the probability. We use the measurable section
of the actual space of algebraic primes to justify joint measurability. -/
theorem law_of_invariant {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {F : X → AlgebraicPrime} (mf : Measurable F)
    (aboveP : ∀ x, (F x).p = p) (inv : ∀ a : GalQ, μ.map (fun x => a • F x) = μ.map F) :
    μ.map F = AlgebraicPrime.lawAt p := by
  have mt : Measurable (fun y : GalQ × X => y.1 • F y.2) := by
    convert ((AlgebraicPrime.measurable_smul_const (AlgebraicPrime.base p)).comp
      (measurable_fst.mul (measurable_sec.comp (mf.comp measurable_snd)))) using 1
    funext y
    change y.1 • F y.2 = (y.1 * sec (F y.2)) • AlgebraicPrime.base p
    rw [mul_smul, ← aboveP y.2,sec_smul]
  ext U b
  have ms := mt b
  have k := (Measure.prod_apply (μ := haar) (ν := μ) ms).symm.trans
    (Measure.prod_apply_symm ms)
  have l (a : GalQ) : μ ((fun x => a • F x) ⁻¹' U) = μ.map F U := by
    have me : Measurable (fun x => a • F x) := mf.const_smul a
    rw [← Measure.map_apply me b,inv]
  have r (x : X) : haar ((fun a : GalQ => a • F x) ⁻¹' U) = AlgebraicPrime.lawAt p U := by
    rw [← Measure.map_apply (AlgebraicPrime.measurable_smul_const _) b,
      AlgebraicPrime.map_haar,aboveP]
  change (∫⁻ a : GalQ, μ ((fun x => a • F x) ⁻¹' U) ∂haar) =
    ∫⁻ x : X, haar ((fun a : GalQ => a • F x) ⁻¹' U) ∂μ at k
  simpa only [l,r,lintegral_const,measure_univ,mul_one] using k

theorem recovered_law (h : Matches γ c) (p : Nat.Primes) :
    ∃ f : L.Place → AlgebraicPrime,
      MeasurePreserving f (curveLaw c p) (AlgebraicPrime.lawAt p) ∧
      (∀ x, (f x).p = p) ∧ ∀ᵐ x ∂curveLaw c p, Realizes γ c x p (f x) := by
  obtain ⟨f,m,e,a⟩ := measured_mark h p
  have := curve_probability h p
  exact ⟨f, ⟨m,law_of_invariant m e (mark_invariant h m a)⟩, e,a⟩

theorem raw_law (h : Matches γ c) (p : Nat.Primes) (n : 0 < j) :
    (atDegree c.κTotal p j).map (fun z => decode p j (γ z)) =
      ENNReal.ofReal (Real.log p) • AlgebraicPrime.lawAt p := by
  obtain ⟨f,m,_,a⟩ := recovered_law h p
  simpa [m.map_eq] using (degree_law h n m.measurable a 1).symm

end ReturnComparison.Gaussian
