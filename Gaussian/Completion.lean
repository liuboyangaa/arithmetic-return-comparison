import Gaussian.GeometricLaw
import Gaussian.Rotation
import GaussianModel.QuaternionForms.Cone.PeriodicPlaces

/-! Every geometric completion at every finite prime.
No exceptional set and no choice of independent mark. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory Filter Topology Set
open GaussianFoundations
open GaussianFoundations.Motives.Conductors (Setting)
open QuaternionForms.Cone
open scoped ENNReal

variable {Z : Flow} {γ : Z →ₜ* GalQ} {κ : Measure Z}
  {D : Spot → Subgroup Z} {μ : Spot → Measure Z}
  {S : Zeros.Spectrum Z} {E : Zeros.Energy Z}
  {p : Nat.Primes} {j : ℕ} {v : AlgebraicPrime}

open QuaternionForms QuaternionForms.Translations GaussianFoundations.Laurent

variable {L : Type} [CField L] {α : Translations L Z} {o : α.Place}

theorem geometric_returns (A : Cone.Arithmetic α κ) (data : Setting E κ S γ)
    (sur : Function.Surjective γ) (h : o.IsOver p) :
    ∃! v, Carries γ o.D p v := by
  obtain ⟨D,μ,s,e,_⟩ := A.exists_splits h (A.nonempty_completion o).some
  rw [← e]
  exact split_reconstruction data sur s p

theorem completion_slice (C : o.Completion) {Y} (y : C.disc.Obeys Y)
    (p : Nat.Primes) (n : 0 < j) :
    (atDegree (C.measure p) p j).map γ =
    ENNReal.ofReal (Real.log p) •
      ((Y.measure 1 1).restrict (pos ⁻¹' {j * Real.log p})).map
        (γ ∘ (Subtype.val : o.D → Z)) := by
  have m : Measurable γ := γ.continuous.measurable
  have sub : (pos : o.D → ℝ) ⁻¹' {j * Real.log p} ⊆ pos ⁻¹' Ioi 0 :=
    preimage_mono (singleton_subset_iff.mpr (mul_pos (Nat.cast_pos.mpr n) (log_prime_pos p)))
  rw [atDegree,Motives.Conductors.slice,Place.Completion.measure,Measure.restrict_smul,
    Measure.restrict_map measurable_subtype_coe (Z.measurable_pos (measurableSet_singleton _)),
    Measure.map_smul _ m.aemeasurable, Measure.map_map m measurable_subtype_coe]
  change ENNReal.ofReal (Real.log p) •
    (C.disc.crossing.restrict (pos ⁻¹' {j * Real.log p})).map _ = _
  rw [← Measure.restrict_restrict_of_subset sub,y.crossing_pos,
    Measure.restrict_restrict_of_subset sub]

theorem completion_invariance (A : Cone.Arithmetic α κ) (h : o.IsOver p)
    (C : o.Completion) (n : 0 < j) (z : Z) (m : z ∈ o.D) (t : Z.pos z = 0) :
    ((atDegree (C.measure p) p j).map γ).map (· * γ z) =
      (atDegree (C.measure p) p j).map γ := by
  have := A.closed
  obtain ⟨D,μ,s,_,e⟩ := A.exists_splits h C
  obtain ⟨Y,y,_⟩ := C.disc.exists_obeys
  have im := (e ▸ C.local h y : Cone.Local p (μ p) _ _).image s A.full
  rw [completion_slice C y p n,Measure.map_smul _ (by fun_prop)]
  let π := γ.comp (Cocompact.incl o.D).toContinuousMonoidHom
  exact congrArg (fun ν : Measure GalQ => ENNReal.ofReal (Real.log p) • ν)
    (rotation_invariant (Y := Y) im π (u := ⟨z,m⟩) t {j * Real.log p}
      (measurableSet_singleton _))

theorem completion_exact (A : Cone.Arithmetic α κ) (data : Setting E κ S γ)
    (h : o.IsOver p) (C : o.Completion) (n : 0 < j) (m : Carries γ o.D p v) :
    (atDegree (C.measure p) p j).map γ = ENNReal.ofReal (Real.log p) • sliceKernel j v := by
  obtain ⟨D,μ,s,d,e⟩ := A.exists_splits h C
  rw [← e]
  refine split_exact data s n (d.symm ▸ m) ?_
  rw [d,e]
  exact completion_invariance A h C n

end ReturnComparison.Gaussian
