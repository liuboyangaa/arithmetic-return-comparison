import Gaussian.Cylinders

/-! Probability at a single point and a single positive return time.
Off the support both probabilities vanish. Within it the bounds are
independent of the size of the finite observation. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory Set
open GaussianFoundations GaussianFoundations.Crossings GaussianFoundations.Cross
open scoped Classical ENNReal

variable {Z : Flow} {L : Lin} [World L] [Sheaves L] [Places L]
  {c : GaussianFoundations.Curve L Z} {γ : Z →ₜ* GalQ} {v : AlgebraicPrime}
  {p : Nat.Primes} {x : L.Place} {t : Level GalQ} {z : Z} {j : ℕ}
  [MovingDivisors c] [Graphs c] [GraphBoxes c]

def returnLaw (γ : Z →ₜ* GalQ) (c : GaussianFoundations.Curve L Z)
    [MovingDivisors c] [Graphs c] [GraphBoxes c] (x : L.Place)
    (p : Nat.Primes) (j : ℕ) : Measure GalQ :=
  ENNReal.ofReal (Real.log p * c.ord p x)⁻¹ • (atDegree (c.κ x) p j).map γ

structure ReturnData (γ : Z →ₜ* GalQ) (c : GaussianFoundations.Curve L Z)
    [MovingDivisors c] [Graphs c] [GraphBoxes c] (x : L.Place)
    (p : Nat.Primes) (v : AlgebraicPrime) : Prop where
  exactAt : Realizes γ c x p v
  atPrime : Over c p x
  mass : ∀ l : ℕ, 0 < l → (c.κ x).real (level Z (l * Real.log p)) = Real.log p * c.ord p x

theorem ReturnData.total (d : ReturnData γ c x p v) : 0 < Real.log p * c.ord p x :=
  mul_pos (log_pos p) (d.atPrime.ord_pos d.atPrime.length)

theorem return_apply (d : ReturnData γ c x p v) {U : Set GalQ} (m : MeasurableSet U) :
    (returnLaw γ c x p j).real U =
      (Real.log p * c.ord p x)⁻¹ * (c.κ x).real (crossingPart γ p j U) := by
  rw [returnLaw,Measure.real,Measure.smul_apply,smul_eq_mul,local_apply _ _ _ _ _ m,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr d.total.le)]
  rfl

theorem return_prob (d : ReturnData γ c x p v) (n : 0 < j) :
    IsProbabilityMeasure (returnLaw γ c x p j) := by
  have fin : IsFiniteMeasure (atDegree (c.κ x) p j) :=
    ⟨by rw [atDegree,Motives.Conductors.slice,Measure.restrict_apply_univ]
        exact lt_top_iff_ne_top.mpr
          ((c.radon_κ x).level (mul_pos (Nat.cast_pos.mpr n) (log_pos p)).ne')⟩
  have : IsFiniteMeasure (returnLaw γ c x p j) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  refine ⟨?_⟩
  have eq := return_apply (j := j) d MeasurableSet.univ
  simp only [crossingPart,preimage_univ,univ_inter,d.mass j n,inv_mul_cancel₀ d.total.ne'] at eq
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp
    (by simpa [Measure.real] using eq)

theorem return_carried (hp : v.p.Prime) (d : ReturnData γ c x p v) (j : ℕ) :
    ∀ᵐ g ∂returnLaw γ c x p j, g ∈ slice (localGroup v hp) j := by
  unfold returnLaw
  apply Measure.ae_smul_measure
  refine (ae_map_iff γ.continuous.measurable.aemeasurable
    (all_residues_compact hp j).measurableSet).mpr ?_
  filter_upwards [ae_restrict_of_ae d.atPrime.ae_mem,
    ae_restrict_mem (μ := c.κ x) (measurableSet_level (j * Real.log p))] with z m e
  exact (marks_at d.exactAt j m e).2.choose_spec

theorem return_block (d : ReturnData γ c x p v) (t : Level GalQ)
    (e : Z.pos z = j * Real.log p) :
    (returnLaw γ c x p j).real (block t (t.q (γ z))) =
      (Real.log p * c.ord p x)⁻¹ * weight c x γ t z := by
  rw [return_apply d ((block_clopen ..).isOpen.measurableSet),weight,packet,e]
  rfl

theorem return_zero {μ : Measure GalQ} {C U : Set GalQ} (k : ∀ᵐ g ∂μ, g ∈ C)
    (no : ¬ ∃ g ∈ C, g ∈ U) : μ.real U = 0 := by
  have e : U =ᵐ[μ] ∅ := Filter.eventuallyEqSet_iff.mpr
    (k.mono fun g h => iff_of_false (fun a => no ⟨g,h,a⟩) (notMem_empty _))
  simp [measureReal_congr e]

theorem return_cell_bounds [Arith c] (hp : v.p.Prime) (d : ReturnData γ c x p v)
    (n : 0 < j) (t : Level GalQ) (b : t.Q) :
    (1 - ((p : ℝ)^j)⁻¹) * (returnLaw γ c x p j).real (block t b) ≤
      (cosetLaw hp j).real (block t b) ∧
    (cosetLaw hp j).real (block t b) ≤
      (1 + ((p : ℝ)^j)⁻¹) * (returnLaw γ c x p j).real (block t b) := by
  by_cases can : ∃ g ∈ slice (localGroup v hp) j, g ∈ block t b
  · obtain ⟨g,mg,rfl'⟩ := can
    change t.q g = b at rfl'
    subst b
    have ng := mg
    have eq : atPlace γ c x p = localGroup v hp := d.exactAt.2.choose_spec.1
    rw [← eq,read_place] at ng
    obtain ⟨z,m,e,rfl⟩ := ng
    have time : Z.pos z = j * Real.log p := by simpa using e
    rw [return_block d t time]
    have r : 0 < ((observed hp t).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_,observed_one hp t⟩)
    obtain ⟨l,k⟩ := packet_estimate hp d.exactAt d.atPrime d.mass m time n t
    have a := d.total
    have y := coset_card hp mg t
    rw [inv_mul_eq_div]
    constructor <;> apply (mul_le_mul_iff_left₀ r).mp <;>
      rw [y,← mul_div_assoc,div_mul_eq_mul_div]
    · exact (div_le_one a).mpr l
    · exact (one_le_div a).mpr k
  · rw [return_zero (return_carried hp d j) can,return_zero (coset_carried hp j) can]
    simp

end ReturnComparison.Gaussian
