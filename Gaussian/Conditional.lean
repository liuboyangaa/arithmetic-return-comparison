import Gaussian.Haar

/-! Disintegration over the actual mark, without presupposing any
kernel on the Gaussian domain. Give the fibre law by a formula at every
finite place. Its value at the infinite places is unused. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory Set
open GaussianFoundations GaussianFoundations.Crossings GaussianFoundations.Cross
open GaussianFoundations.Motives.Conductors (Matches)
open scoped Classical ENNReal

variable {v : AlgebraicPrime} {j : ℕ} {p : Nat.Primes} {U : Set GalQ}
  {B : Set AlgebraicPrime}

def sliceKernel (j : ℕ) (u : AlgebraicPrime) : Measure GalQ :=
  if h : u.p.Prime then cosetLaw h j else 0

theorem kernel_eq (j : ℕ) (hp : v.p.Prime) : sliceKernel j v = cosetLaw hp j := by
  simp [sliceKernel,hp]

theorem kernel_conj (j : ℕ) (hp : v.p.Prime) (a : GalQ) :
    sliceKernel j (a • v) = (inertiaHaar hp).map (fun i => spreadElement hp j (a,i)) := by
  rw [kernel_eq (v := a • v) j hp]
  exact (coset_transport (w := a • v) (a := a) hp hp j (rfl : a • v = a • v)).symm

theorem kernel_apply (j : ℕ) (hp : v.p.Prime) (a : GalQ) (m : MeasurableSet U) :
    sliceKernel j (a • v) U =
      inertiaHaar hp ((Prod.mk a) ⁻¹' (spreadElement hp j ⁻¹' U)) := by
  have me : Measurable (fun i => spreadElement hp j (a,i)) :=
    (spread_cont hp j).measurable.comp measurable_prodMk_left
  rw [kernel_conj j hp a,Measure.map_apply me m]
  rfl

theorem measurable_kernel (j : ℕ) (m : MeasurableSet U) :
    Measurable (fun w => sliceKernel j w U) := by
  rw [AlgebraicPrime.measurable_iff]
  intro q
  by_cases r : (AlgebraicPrime.base q).p.Prime
  · simp only [kernel_apply j r _ m]
    exact measurable_measure_prodMk_left ((spread_cont r j).measurable m)
  · simp only [sliceKernel,AlgebraicPrime.smul_p,r,dite_false]
    exact measurable_const

theorem spread_joint (hp : v.p.Prime) (e : v.p = p) (n : 0 < j)
    (m : MeasurableSet U) (b : MeasurableSet B) :
    spreadMeasure hp j (U ∩ decode p j ⁻¹' B) =
      ∫⁻ w in B, sliceKernel j w U ∂AlgebraicPrime.lawAt p := by
  have md := (decode_measurable p n) b
  have ma := AlgebraicPrime.measurable_smul_const v
  have eq := AlgebraicPrime.map_haar v
  rw [e] at eq
  rw [spreadMeasure,Measure.map_apply (spread_cont hp j).measurable (m.inter md),
    Measure.prod_apply ((spread_cont hp j).measurable (m.inter md)),← eq,
    ← lintegral_indicator b,lintegral_map ((measurable_kernel j m).indicator b) ma]
  refine lintegral_congr fun a => ?_
  have d (i : localInertia hp) : decode p j (spreadElement hp j (a,i)) = a • v :=
    decode_eq n (marks_conj ⟨e,hp,from_inertia (frob_slice hp j) i.property⟩ a)
  by_cases r : a • v ∈ B
  · rw [indicator_of_mem r,kernel_apply j hp a m]
    congr 1
    ext i
    simp [d,r]
  · rw [indicator_of_notMem r]
    convert measure_empty (μ := inertiaHaar hp) using 2
    ext i
    simp [d,r]

variable {Z : Flow} {L : Lin} [World L] [Sheaves L] [Places L]
  {c : GaussianFoundations.Curve L Z} {γ : Z →ₜ* GalQ}
  [MovingDivisors c] [Graphs c] [GraphBoxes c] {f : L.Place → AlgebraicPrime}

/-- No normalization at individual points is being assumed. -/
def crossingPart (γ : Z →ₜ* GalQ) (p : Nat.Primes) (j : ℕ) (U : Set GalQ) :=
  γ ⁻¹' U ∩ level Z (j * Real.log p)

theorem measurable_part (γ : Z →ₜ* GalQ) (p : Nat.Primes) (j : ℕ)
    (m : MeasurableSet U) : MeasurableSet (crossingPart γ p j U) :=
  (γ.continuous.measurable m).inter (measurableSet_level _)

theorem restricted_crossing (h : Matches γ c) (n : 0 < j)
    (mf : Measurable f) (r : ∀ᵐ x ∂curveLaw c p, Realizes γ c x p (f x))
    (m : MeasurableSet U) (b : MeasurableSet B) :
    (∫⁻ x in f ⁻¹' B, c.κ x (crossingPart γ p j U)) =
      (atDegree c.κTotal p j).map γ (U ∩ decode p j ⁻¹' B) := by
  have := Zeros.riemann Main.riemann
  have := arith h.arithmetic
  have me : Measurable γ := γ.continuous.measurable
  have test := m.inter ((decode_measurable p n) b)
  rw [← lintegral_indicator (mf b), Measure.map_apply me test,
    atDegree,Motives.Conductors.slice,Measure.restrict_apply (me test),
    total_apply c ((me test).inter (measurableSet_level _))]
  rw [curveLaw,ae_withDensity_iff (measurable_ord c p).ennreal_ofReal] at r
  refine lintegral_congr_ae ?_
  filter_upwards [c.isLocal,level_eq c p n.ne',r] with x loc mass k
  by_cases pos : ENNReal.ofReal (c.ord p x) = 0
  · have zero : c.κ x (level Z (j * Real.log p)) = 0 := by
      apply (measureReal_eq_zero_iff
        (loc.radon.level (mul_pos (Nat.cast_pos.mpr n) (log_pos p)).ne')).mp
      rw [mass, le_antisymm (ENNReal.ofReal_eq_zero.mp pos) (ord_nonneg c p x),mul_zero]
    rw [measure_inter_null_of_null_right _ zero]
    by_cases l : f x ∈ B
    · rw [indicator_of_mem (show x ∈ f ⁻¹' B from l)]
      exact measure_inter_null_of_null_right _ zero
    · exact indicator_of_notMem (show x ∉ f ⁻¹' B from l) _
  have e : (γ ⁻¹' (U ∩ decode p j ⁻¹' B) ∩ level Z (j * Real.log p)) =ᵐ[c.κ x]
      (crossingPart γ p j U ∩ {z | f x ∈ B}) := by
    filter_upwards [loc.ae_mem] with z hz
    apply propext
    simp only [crossingPart,mem_inter_iff,mem_preimage,mem_ofPred_eq]
    by_cases t : Z.pos z = j * Real.log p
    · rw [decode_eq n (marks_at (k pos) j hz t)]
      tauto
    · simp [t]
  rw [measure_congr e]
  by_cases l : f x ∈ B <;> simp [l]

theorem conditional_law (h : Matches γ c) (n : 0 < j)
    (mf : Measurable f) (r : ∀ᵐ x ∂curveLaw c p, Realizes γ c x p (f x))
    (m : MeasurableSet U) (b : MeasurableSet B) :
    (∫⁻ x in f ⁻¹' B, c.κ x (crossingPart γ p j U)) =
      ENNReal.ofReal (Real.log p) * ∫⁻ w in B, sliceKernel j w U ∂AlgebraicPrime.lawAt p := by
  have e := AlgebraicPrime.base_p (.inr p.property)
  have hp : (AlgebraicPrime.base p).p.Prime := by rw [e]; exact p.property
  have eq := gaussian_law h hp n
  rw [e] at eq
  rw [restricted_crossing h n mf r m b,eq,Measure.smul_apply,smul_eq_mul,
    spread_joint hp e n m b]

end ReturnComparison.Gaussian
