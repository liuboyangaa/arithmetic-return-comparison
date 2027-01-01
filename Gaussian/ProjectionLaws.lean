import Gaussian.TimeZero

/-! Project the normalized measures to a common observation, including
each finite Galois quotient. -/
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
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {V : Set (ℝ × G)} {f : GalQ →ₜ* G} {U : Set G}

def observedCoset (f : GalQ →ₜ* G) (hp : v.p.Prime) (j : ℕ) :=
  (prob ((localInertia hp).map f.toMonoidHom)).map (f (v.frob ^ j) * ·)

theorem kernel_projection (f : GalQ →ₜ* G) (hp : v.p.Prime) (j : ℕ) :
    (sliceKernel j v).map f = observedCoset f hp j := by
  have c : IsCompact (localInertia hp : Set GalQ) := all_residues_compact hp 0
  have d : prob (localInertia hp) = (inertiaHaar hp).map Subtype.val := by
    rw [prob,dite_eq_left c]; rfl
  have n : Measurable f := f.continuous.measurable
  have n₁ : Measurable f.toMonoidHom := n
  rw [kernel_eq j hp,cosetLaw,observedCoset,← map_prob c _ f.continuous,d,
    Measure.map_map n (by fun_prop), Measure.map_map n₁ measurable_subtype_coe,
    Measure.map_map (measurable_const_mul _) (n₁.comp measurable_subtype_coe)]
  congr 1
  ext i
  simp

theorem positive_projection (a : φ.PresentsCover N α) (h : CoversGal N γ)
    (n : x.IsOver p) (B : x.Completion) (m : Carries γ x.D p v) (hp : v.p.Prime)
    (f : GalQ →ₜ* G) (r : 0 < j) :
    (atDegree (B.measure p) p j).map (f ∘ γ) =
      ENNReal.ofReal (Real.log p) • observedCoset f hp j := by
  obtain ⟨_,_,_,A,d⟩ := presentation_data a h
  have u : Measurable γ := γ.continuous.measurable
  have k : Measurable f := f.continuous.measurable
  rw [← Measure.map_map k u,completion_exact A d n B r m,
    Measure.map_smul _ k.aemeasurable,kernel_projection f hp]

theorem negative_projection (a : φ.PresentsCover N α) (h : CoversGal N γ)
    (n : x.IsOver p) (B : x.Completion) (m : Carries γ x.D p v) (hp : v.p.Prime)
    (f : GalQ →ₜ* G) (r : 0 < j) :
    ((B.measure p).restrict (Z.pos ⁻¹' {-(j * Real.log p)})).map (f ∘ γ) =
      ENNReal.ofReal (((p:ℝ)^j)⁻¹ * Real.log p) • (observedCoset f hp j).map Inv.inv := by
  obtain ⟨_,_,_,A,d⟩ := presentation_data a h
  have u : Measurable γ := γ.continuous.measurable
  have k : Measurable f := f.continuous.measurable
  rw [← Measure.map_map k u,negative_completion A d n B r m,
    Measure.map_smul _ k.aemeasurable,Measure.map_map k measurable_inv,
    show f ∘ Inv.inv = Inv.inv ∘ f from funext fun _ => map_inv _ _,
    ← Measure.map_map measurable_inv k,kernel_projection f hp]

variable [Fact (p : ℕ).Prime]

theorem zero_projection (a : φ.PresentsCover N α) (h : CoversGal N γ)
    (n : x.IsOver p) (B : x.Completion) (m : Carries γ x.D p v)
    (f : GalQ →ₜ* G) (t : MeasurableSet U) (k : 1 ∉ U) :
    B.measure p (zeroEvent γ (f ⁻¹' U)) = ENNReal.ofReal (Real.log p) *
      ∫⁻ r in Ioi (-1:ℝ), prob ((upperGroup p v r).map f.toMonoidHom) U := by
  have u : Measurable f := f.continuous.measurable
  rw [zero_upper a h n B m (u t) (by simpa using k)]
  apply congrArg (ENNReal.ofReal (Real.log p) * ·)
  apply lintegral_congr
  intro r
  have c : IsCompact (upperGroup p v r : Set GalQ) := by
    rw [← intrinsic_upper a h n B m]
    exact (geoRam_compact B n _).image γ.continuous
  exact (Measure.map_apply u t).symm.trans
    (congrArg (fun ν : Measure G => ν U) (map_prob c f.toMonoidHom f.continuous))

end ReturnComparison.Gaussian
