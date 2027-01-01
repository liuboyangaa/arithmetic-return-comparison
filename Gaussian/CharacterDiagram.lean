import Gaussian.AlignedTransport

/-! The entire diagram of open-subgroup character semirings. Equality
of the pointed images suffices for a unique compatible comparison.
This equality is established for absolute covers of a common theta. -/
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

variable {Λ : Lin} [World Λ] {Θ : Theta Λ} {N : Cover Θ Z}
  {φ : OpsIn L Λ}
  {Y : Flow} {K : Type} [CField K] {β : Translations K Y} {ψ : OpsIn K Λ}
  {M : Cover Θ Y} {q : Onto Z Y} {i : K →ₒ L}

variable {x : α.Place} {y : β.Place} {spot : Spot}

variable {A : y.Completion} {B : x.Completion}

open GaussianFoundations.Places
variable {Ω : Lin} [World Ω] [Sheaves Ω] [Places Ω]
  {R : Realisation N Ω} {u : Ω.Place} {E' : Type} [OpField E']

open LanglandsGroupTheory
open Maass.Legs (CoverPoint)
namespace Spectrum
open MulAction
variable {z z' : Z} {H J : Subgroup GalQ} {T : Subgroup Z}

variable {n m : ℕ} {b : Branch}

variable {δ : Y →ₜ* GalQ} {d : GalQ} {f : Z →ₜ* Y}
  {Λ' : Lin} [World Λ'] {Θ' : Theta Λ'} {M' : Cover Θ' Y} {ψ' : OpsIn K Λ'}

def readings (α : Translations L Z) (γ : Z →ₜ* GalQ) (H : Subgroup GalQ) : Set (Readout H) :=
  (observe α γ H).rangeS

def SameReadings (α : Translations L Z) (γ : Z →ₜ* GalQ)
    (β : Translations K Y) (δ : Y →ₜ* GalQ) : Prop :=
  ∀ H : Subgroup GalQ, IsOpen (H : Set GalQ) → readings α γ H = readings β δ H

abbrev MatchFamily (γ : Z →ₜ* GalQ) (δ : Y →ₜ* GalQ) :=
  ∀ H : Subgroup GalQ, IsOpen (H : Set GalQ) →
    positive (above γ H) ≃+* positive (above δ H)

def ReadsAll (α : Translations L Z) (γ : Z →ₜ* GalQ) (β : Translations K Y) (δ : Y →ₜ* GalQ)
    (E : MatchFamily γ δ) : Prop :=
  ∀ H oH χ, observe β δ H (E H oH χ) = observe α γ H χ

variable [Integers.Large Λ] [Integers.Large Λ']

theorem readings_le (a : φ.PresentsCover N α) (h : CoversGal N γ)
    (c : ψ.PresentsCover M β) (k : CoversGal M δ) (le : M.field ≤ N.field)
    (oH : IsOpen (H : Set GalQ)) :
    readings β δ H ⊆ readings α γ H := by
  obtain ⟨f,t⟩ := aligned_transport a h c k le
  have s : Sends 1 H H := Sends.one le_rfl
  rintro _ ⟨χ,rfl⟩
  refine ⟨pull t s χ,(observe_pull a h c k t s oH χ).trans ?_⟩
  change ((fun b : Branch => χ.val (input β δ H (b.move 1))) : Readout H) =
    ↑(fun b : Branch => χ.val (input β δ H b))
  simp [Branch.move]

theorem same_absolute (a : φ.PresentsCover N α) (h : CoversGal N γ)
    (c : ψ.PresentsCover M β) (k : CoversGal M δ) (x : IsAbsolute N) (y : IsAbsolute M) :
    SameReadings α γ β δ :=
  fun _ oH => Set.Subset.antisymm (readings_le c k a h (y.le N) oH)
    (readings_le a h c k (x.le M) oH)

theorem unique_diagram (a : φ.PresentsCover N α) (h : CoversGal N γ)
    (c : ψ'.PresentsCover M' β) (k : CoversGal M' δ) (same : SameReadings α γ β δ) :
    ∃! E : MatchFamily γ δ, ReadsAll α γ β δ E := by
  have w (H : Subgroup GalQ) (oH : IsOpen (H : Set GalQ)) :=
    observation_unique (observe_injective a h oH) (observe_injective c k oH) (same H oH)
  choose E e using fun H oH => (w H oH).exists
  exact ⟨E,e,fun F r => funext fun H => funext fun oH =>
    (w H oH).unique (r H oH) (e H oH)⟩

theorem absolute_diagram (a : φ.PresentsCover N α) (h : CoversGal N γ)
    (c : ψ.PresentsCover M β) (k : CoversGal M δ) (x : IsAbsolute N) (y : IsAbsolute M) :
    ∃! E : MatchFamily γ δ, ReadsAll α γ β δ E :=
  unique_diagram a h c k (same_absolute a h c k x y)

end Spectrum

end ReturnComparison.Gaussian
