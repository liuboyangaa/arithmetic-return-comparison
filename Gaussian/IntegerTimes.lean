import Gaussian.ProjectionLaws

/-! The mass of an arbitrary Borel subset is the sum over all
integer times. This works even for sets of infinite mass. -/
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

def clockLabel (γ : Z →ₜ* GalQ) (f : GalQ →ₜ* G) (z : Z) := (Z.pos z,f (γ z))

omit [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] in
theorem clock_meas (γ : Z →ₜ* GalQ) (f : GalQ →ₜ* G) :
    Measurable (clockLabel γ f) :=
  Z.measurable_pos.prodMk (f.continuous.measurable.comp γ.continuous.measurable)

theorem degree_support (A : Cone.Arithmetic α κ) (n : x.IsOver p) (B : x.Completion) :
    ∀ᵐ z ∂B.measure p, ∃ l : ℤ, Z.pos z = l * Real.log p := by
  obtain ⟨D,μ,s,_,e⟩ := A.exists_splits n B
  rw [← e]
  exact (s.mem p).mono fun z b => (split_length s p).dvd z b.1

def stamp (p : Nat.Primes) (l : ℤ) : ℝ := l * Real.log p

theorem stamp_injective (p : Nat.Primes) : Function.Injective (stamp p) := by
  intro l k e
  unfold stamp at e
  exact_mod_cast mul_right_cancel₀ (Cone.log_prime_pos p).ne' e

omit [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] in
theorem total_by_degree {ν : Measure Z}
    (n : ∀ᵐ z ∂ν, ∃ l : ℤ, Z.pos z = l * Real.log p)
    (V : Set (ℝ × G)) (w : MeasurableSet V) (γ : Z →ₜ* GalQ) (f : GalQ →ₜ* G) :
    ν (clockLabel γ f ⁻¹' V) =
    ∑' l : ℤ, ν (((f ∘ γ) ⁻¹' (Prod.mk (stamp p l) ⁻¹' V)) ∩ Z.pos ⁻¹' {stamp p l}) := by
  let D (l : ℤ) := ((f ∘ γ) ⁻¹' (Prod.mk (stamp p l) ⁻¹' V)) ∩ Z.pos ⁻¹' {stamp p l}
  have d : Pairwise (fun i j => Disjoint (D i) (D j)) := by
    intro i j h
    exact Set.disjoint_left.mpr fun z m b =>
      h (stamp_injective p ((show Z.pos z = stamp p i from m.2).symm.trans b.2))
  have ms (l) : MeasurableSet (D l) :=
    ((show Measurable (f ∘ γ) from f.continuous.measurable.comp γ.continuous.measurable)
      (measurable_prodMk_left w)).inter (Z.measurable_pos (measurableSet_singleton _))
  rw [← measure_iUnion d ms]
  apply measure_congr
  filter_upwards [n] with z a
  apply propext
  constructor
  · intro b
    obtain ⟨l,e⟩ := a
    have k : Z.pos z = stamp p l := e
    exact mem_iUnion.mpr ⟨l,show (stamp p l, f (γ z)) ∈ V from k ▸
      (show (Z.pos z, f (γ z)) ∈ V from b),k⟩
  · intro b
    obtain ⟨l,m,k⟩ := mem_iUnion.mp b
    change Z.pos z = stamp p l at k
    change (Z.pos z,f (γ z)) ∈ V
    rw [k]
    exact m

end ReturnComparison.Gaussian
