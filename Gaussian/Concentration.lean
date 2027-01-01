import Gaussian.Motion
import GaussianModel.Foundations.Motives.Crossings.Defs

/-! Recover the whole return subgroup at a point of a Gaussian curve from
the source setting and a pointwise inclusion on the first slice. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory Set
open GaussianFoundations GaussianFoundations.Cross
open GaussianFoundations.Motives.Conductors (Setting slice_univ)

variable {Z : Flow} {L : Lin} [World L] [Sheaves L] [Places L]
  {c : GaussianFoundations.Curve L Z}
  {x : L.Place} {v : AlgebraicPrime} {γ : Z →ₜ* GalQ} {p : ℕ}
  {κ : Measure Z} {S : Zeros.Spectrum Z}

def atPlace (γ : Z →ₜ* GalQ) (c : GaussianFoundations.Curve L Z)
    (x : L.Place) (p : ℕ) :=
  integralReturns (motion γ) (c.stab x) (Real.log p)

theorem read_place (n : ℤ) (g : GalQ) :
    g ∈ slice (atPlace γ c x p) n ↔
    ∃ z ∈ c.stab x, Z.pos z = (n : ℝ) * Real.log p ∧ γ z = g :=
  read_slice (motion γ) _ _ _ _

variable [MovingDivisors c] [Graphs c] [GraphBoxes c]

theorem concentration (sol : Solved c.square κ S) (hp : p.Prime)
    (l : Z.HasLength (c.stab x) (Real.log p)) (j : ℕ) (pos : 0 < j) :
    ∀ᵐ z ∂atDegree κ p j, γ z ∈ saturation (slice (atPlace γ c x p) j) := by
  have := l.pos
  have big := (orbits_point (c.place x) l).le_measure sol.crosses l.pos.le (by positivity)
    (fun _ => l.multiple j) (weight_one sol.binomial (by positivity))
  have total := slice_univ sol.full hp pos
  rw [Motives.Conductors.slice, Measure.restrict_apply_univ] at total
  have m := (isCompact_classes (c.isClosed_stab x) (j * Real.log p)).measurableSet
  rw [atDegree, Motives.Conductors.slice, ← Measure.restrict_congr_set
    (ae_eq_of_subset_of_measure_ge (t := Z.pos ⁻¹' {j * Real.log p}) (fun _ => pos_of_classes)
      (by simpa [total, iUnion_const] using! big) m.nullMeasurableSet (by simp [total]))]
  apply ae_restrict_of_forall_mem m
  rintro _ ⟨a, y, hy, e, rfl⟩
  exact ⟨γ y, (read_place _ _).mpr ⟨y, hy, by simpa using e, rfl⟩, γ a, by simp⟩

theorem at_place_eq [Zeros.Riemann] (data : Setting c.square.energy κ S γ)
    (sur : Function.Surjective γ) (hp : v.p.Prime)
    (l : Z.HasLength (c.stab x) (Real.log v.p))
    (sel : ∀ z ∈ c.stab x, Z.pos z = Real.log v.p → v.IsFrob (γ z)) :
    atPlace γ c x v.p = localGroup v hp := by
  have full := Zeros.IsFull.out data.crosses data.gives
  have sol : Solved c.square κ S :=
    ⟨data.crosses, data.gives, data.integral, full, Zeros.binomial data.gives data.crosses full⟩
  let m := marked γ sur (c.stab x) (c.isClosed_stab x) _ l.mem l.dvd
  refine from_setting data hp _ m.first_label ?_ m.compact_slice (concentration sol hp l)
  intro g hg
  obtain ⟨z, hz, e, rfl⟩ := (read_place _ _).mp hg
  exact sel z hz (by simpa using e)

end ReturnComparison.Gaussian
