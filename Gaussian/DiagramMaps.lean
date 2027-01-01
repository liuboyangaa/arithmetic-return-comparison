import Gaussian.CharacterDiagram

/-! Naturality for all field embeddings, for any lifts. Pullback
of characters is independent of choices. -/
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

variable [Integers.Large Λ] [Integers.Large Λ']

theorem pull_unique (a : φ.PresentsCover N α) (h : CoversGal N γ)
    (c : ψ'.PresentsCover M' β) (k : CoversGal M' δ) {g : Z →ₜ* Y}
    (u : Transports α γ β δ f d) (v : Transports α γ β δ g d)
    (s : Sends d H J) (oH : IsOpen (H : Set GalQ)) (oJ : IsOpen (J : Set GalQ)) :
    pull u s = pull v s := by
  apply RingHom.ext
  intro χ
  apply observe_injective a h oH
  rw [observe_pull a h c k u s oJ,observe_pull a h c k v s oJ]

theorem diagram_natural (a : φ.PresentsCover N α) (h : CoversGal N γ)
    (c : ψ'.PresentsCover M' β) (k : CoversGal M' δ)
    {E : MatchFamily γ δ} (e : ReadsAll α γ β δ E)
    {u : Z →ₜ* Z} {v : Y →ₜ* Y}
    (t : Transports α γ α γ u d) (w : Transports β δ β δ v d)
    (s : Sends d H J) (oH : IsOpen (H : Set GalQ)) (oJ : IsOpen (J : Set GalQ))
    (χ : positive (above γ J)) :
    E H oH (pull t s χ) = pull w s (E J oJ χ) := by
  apply observe_injective c k oH
  rw [e H oH,observe_pull a h a h t s oJ,observe_pull c k c k w s oJ,e J oJ]

theorem field_action (a : φ.PresentsCover N α) (h : CoversGal N γ)
    (d : GalQ) : ∃ u : Z →ₜ* Z, Transports α γ α γ u d := by
  obtain ⟨g,rfl⟩ := cover_onto h d
  exact ⟨_,inner_transport a h g⟩

theorem diagram_transitive {W : Flow} {F : Type} [CField F]
    {ξ : Translations F W} {ρ : W →ₜ* GalQ}
    {E : MatchFamily γ δ} {D : MatchFamily δ ρ}
    (m : ReadsAll α γ β δ E) (n : ReadsAll β δ ξ ρ D) :
    ReadsAll α γ ξ ρ (fun H l => (E H l).trans (D H l)) :=
  fun H l χ => (n H l _).trans (m H l χ)

end Spectrum

end ReturnComparison.Gaussian
