import Gaussian.Decoder
import GaussianModel.Foundations.Motives.Crossings.Uniqueness

/-! Reconstruct a measurable version on the original domain. At each
positive degree the local crossing mass pushes to the same single mark,
with precisely the weight appearing in the Gaussian prime divisor. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory Set
open GaussianFoundations GaussianFoundations.Crossings GaussianFoundations.Cross
open GaussianFoundations.Motives.Conductors (Matches)
open scoped Classical ENNReal

variable {Z : Flow} {L : Lin} [World L] [Sheaves L] [Places L]
  {c : GaussianFoundations.Curve L Z} {γ : Z →ₜ* GalQ}
  {p : Nat.Primes} {x : L.Place} {v : AlgebraicPrime} {j : ℕ}

theorem marks_at (m : Realizes γ c x p v) (j : ℕ) {z : Z} (k : z ∈ c.stab x)
    (e : Z.pos z = j * Real.log p) : Marks p j (γ z) v := by
  obtain ⟨ev,hp,eq,_⟩ := m
  refine ⟨ev,hp,?_⟩
  rw [← eq,read_place]
  exact ⟨z,k,by simpa using e,rfl⟩

variable [MovingDivisors c] [Graphs c] [GraphBoxes c]

theorem decoded_mass (n : 0 < j) (m : Realizes γ c x p v)
    (loc : c.IsLocal x (c.κ x))
    (mass : (c.κ x).real (level Z (j * Real.log p)) = Real.log p * c.ord p x)
    (a : GalQ) (U : Set AlgebraicPrime) :
    c.κ x ((fun z => decode p j (a * γ z * a⁻¹)) ⁻¹' U ∩ level Z (j * Real.log p)) =
      U.indicator (fun _ => ENNReal.ofReal (Real.log p * c.ord p x)) (a • v) := by
  have pos := mul_pos (Nat.cast_pos (α := ℝ).mpr n) (log_pos p)
  rw [measure_congr (s := (fun z => decode p j (a * γ z * a⁻¹)) ⁻¹' U ∩ level Z (j * Real.log p))
    (t := {_z | a • v ∈ U} ∩ level Z (j * Real.log p))
    (loc.ae_mem.mono fun z mz => propext (and_congr_left fun t => by
      rw [mem_preimage,decode_eq n (marks_conj (marks_at m j mz t) a)]
      rfl))]
  by_cases b : a • v ∈ U <;> simp [b, ← mass, loc.radon.level pos.ne']

theorem measured_mark (h : Matches γ c) (p : Nat.Primes) :
    ∃ f : L.Place → AlgebraicPrime, Measurable f ∧ (∀ x, (f x).p = p) ∧
      ∀ᵐ x ∂curveLaw c p, Realizes γ c x p (f x) := by
  have := Zeros.riemann Main.riemann
  have := arith h.arithmetic
  have a := gaussian_return h p
  rw [curveLaw, ae_withDensity_iff (measurable_ord c p).ennreal_ofReal] at a
  obtain ⟨s,full,ms,all⟩ := (a.and (ae_over c p)).exists_measurable_mem
  let D := s ∩ {x | 0 < c.ord p x}
  have md : MeasurableSet D := ms.inter (measurable_ord c p measurableSet_Ioi)
  have ex (x) (b : x ∈ D) : ∃ v, Realizes γ c x p v :=
    ((all x b.1).1 (ENNReal.ofReal_pos.mpr b.2).ne').exists
  have : Nonempty AlgebraicPrime := ⟨AlgebraicPrime.base p⟩
  choose! f k using ex
  let F := D.piecewise f fun _ => AlgebraicPrime.base p
  refine ⟨F, ?_, fun x => ?_, ?_⟩
  · intro U mu
    let g := decode p 1 ∘ γ
    have mg : Measurable g := (decode_measurable p one_pos).comp γ.continuous.measurable
    have b : MeasurableSet {x | c.κ x (g ⁻¹' U ∩ level Z (Real.log p)) ≠ 0} :=
      measurable_κ c ((mg mu).inter (measurableSet_level _)) (measurableSet_singleton 0).compl
    unfold F
    rw [piecewise_preimage]
    convert md.ite b (measurable_const (a := AlgebraicPrime.base p) mu) using 1
    refine congrArg (· ∪ _) (Set.ext fun x => and_congr_left fun m => ?_)
    have r := decoded_mass one_pos (k x m) ((all x m.1).2 m.2).toIsLocal
      (by simpa using (log_mul_ord c p x).symm) 1 U
    simp only [Nat.cast_one, one_mul, inv_one, mul_one, one_smul] at r
    change f x ∈ U ↔ c.κ x ((fun z => decode p 1 (γ z)) ⁻¹' U ∩ level Z (Real.log p)) ≠ 0
    rw [r]
    by_cases t : f x ∈ U <;> simp [t, mul_pos (log_pos p) m.2]
  · by_cases b : x ∈ D
    · simpa [F,b] using (k x b).1
    · simp [F,b,AlgebraicPrime.base_p (.inr p.property)]
  · rw [curveLaw,ae_withDensity_iff (measurable_ord c p).ennreal_ofReal]
    filter_upwards [full] with x m b
    have r : x ∈ D := ⟨m,lt_of_not_ge fun le => b (ENNReal.ofReal_of_nonpos le)⟩
    rw [show F x = f x from piecewise_eq_of_mem _ _ _ r]
    exact k x r

end ReturnComparison.Gaussian
