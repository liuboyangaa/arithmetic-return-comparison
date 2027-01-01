import Gaussian.IntegerTimes

/-! At the archimedean place, the two labels can merge under the
observation. In that case the two measures must be added. -/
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

open GaussianFoundations.Integers
open GaussianFoundations.Motives.GaloisCurveConstruction
open GaussianFoundations.Motives (Onto)

variable {Λ : Lin} [World Λ] [Integers.Large Λ] {Θ : Theta Λ} {N : Cover Θ Z}
  {φ : OpsIn L Λ}
  {Y : Flow} {K : Type} [CField K] {β : Translations K Y} {ψ : OpsIn K Λ}
  {M : Cover Θ Y} {q : Onto Z Y} {i : K →ₒ L}

variable {x : α.Place} {y : β.Place} {spot : Spot}

variable {A : y.Completion} {B : x.Completion}

open QuaternionForms.Ram
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  {V : Set (ℝ × G)} {f : GalQ →ₜ* G} {U : Set G}

def labelLine (f : GalQ →ₜ* G) (g : GalQ) :=
  (archTime g).map fun r => (r, f g)

omit [BorelSpace G] in
theorem label_contribution {ν : Measure Z} (f : GalQ →ₜ* G) {g : GalQ}
    (h : colourTime γ ν g = archTime g) :
    (ν.restrict (γ ⁻¹' {g})).map (clockLabel γ f) = labelLine f g := by
  rw [labelLine,← h,colourTime,Measure.map_map measurable_prodMk_right Z.measurable_pos]
  apply Measure.map_congr
  have m : MeasurableSet (γ ⁻¹' {g}) := γ.continuous.measurable (measurableSet_singleton _)
  filter_upwards [ae_restrict_mem m] with z e
  change γ z = g at e
  simp [clockLabel,e]

theorem arch_measure_formula (a : φ.PresentsCover N α) (h : CoversGal N γ)
    (n : x.IsOver none) (B : x.Completion) (m : ArchCarries γ x.D v) :
    ∃ c, ComplexAt v c ∧ ∀ f : GalQ →ₜ* G,
      (B.measure none).map (clockLabel γ f) = labelLine f 1 + labelLine f c := by
  obtain ⟨_,_,_,A,d⟩ := presentation_data a h
  obtain ⟨c,k,b,g⟩ := completion_colours A d n B m
  refine ⟨c,k,fun f => ?_⟩
  let U := γ ⁻¹' {(1:GalQ)}
  let V := γ ⁻¹' {c}
  have q : ∀ᵐ z ∂B.measure none, z ∈ U ∪ V := b
  have r : Disjoint U V := disjoint_left.mpr fun z j l =>
    k.nontrivial ((show γ z = c from l).symm.trans j)
  have t : MeasurableSet V := γ.continuous.measurable (measurableSet_singleton _)
  have e := Measure.restrict_eq_self_of_ae_mem q
  rw [Measure.restrict_union r t] at e
  rw [← e,Measure.map_add _ _ (clock_meas γ f),label_contribution f (g 1 (.inl rfl)),
    label_contribution f (g c (.inr rfl))]

theorem unique_conjugation {c d : GalQ} (h : ComplexAt v c) (k : ComplexAt v d) :
    c = d := ((k.stabilizer c).mp ((h.stabilizer c).mpr (.inr rfl))).resolve_left h.nontrivial

theorem all_arch_measures (a : φ.PresentsCover N α) (h : CoversGal N γ)
    (n : x.IsOver none) (m : ArchCarries γ x.D v) {c : GalQ} (d : ComplexAt v c)
    (B : x.Completion) (f : GalQ →ₜ* G) :
    (B.measure none).map (clockLabel γ f) = labelLine f 1 + labelLine f c := by
  obtain ⟨w,k,g⟩ := arch_measure_formula (G := G) a h n B m
  rw [unique_conjugation d k]
  exact g f

end ReturnComparison.Gaussian
