import Gaussian.TowerMeasure

/-! Recover genuine full and arithmetic measures from the two towers. -/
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

namespace Layer

theorem lie_measures (a : φ.PresentsCover N α) (h : CoversGal N γ)
    (n : x.IsOver spot) (B : x.Completion) (ν : Measure Z) :
    ReadsMeasures (lieSystem a) (Onto.ofHom (Flow.Hom.id Z)) x spot ν ↔
      ν = B.measure spot := by
  have : Nonempty (LieIndex a) := (small_lie a univ_mem).nonempty
  let q := Onto.ofHom (Flow.Hom.id Z)
  obtain ⟨e,t,_⟩ := lie_isomorphism a
  have k : Separates (lieSystem a) q := by
    intro z w
    rw [← t,← t,e.injective.eq_iff]
    rfl
  obtain ⟨_,_,_,A,_⟩ := presentation_data a h
  rw [unique_outside _ _ (lie_directed a) k A n B, outside]
  obtain ⟨_,_,s,_,m⟩ := A.exists_splits n B
  change ν = ((B.measure spot).map id).restrict {1}ᶜ ↔ _
  rw [Measure.map_id,← m,Measure.restrict_eq_self_of_ae_mem
    ((s.mem spot).mono (fun _ b => show _ ∈ ({1} : Set Z)ᶜ from b.2))]

theorem finite_measures [Motives.HasReadings Λ] (a : φ.PresentsCover N α)
    (h : CoversGal N γ) (n : x.IsOver spot) (B : x.Completion)
    (ν : Measure (Flow.prod GalQ)) :
    ReadsMeasures (finiteSystem a) (coverQuotient h) x spot ν ↔
      ν = outside (coverQuotient h) (B.measure spot) := by
  have := finite_nonempty a
  obtain ⟨e,t,_⟩ := finite_isomorphism a h
  obtain ⟨_,_,_,A,_⟩ := presentation_data a h
  exact unique_outside _ _ (finite_directed a) (fun z w => by
    rw [← t,← t,e.injective.eq_iff]) A n B ν

theorem arithmetic_measures [Motives.HasReadings Λ] (a : φ.PresentsCover N α)
    (h : CoversGal N γ) (n : x.IsOver spot)
    {T : Cover Θ (.prod GalQ)} {δ : Translations K (Flow.prod GalQ)}
    (b : ψ.PresentsCover T δ) (r : Restricts N T (coverQuotient h))
    (m : OverMap φ ψ i) {y : δ.Place} (l : LiesOver i x y)
    (C : y.Completion) (ν : Measure (Flow.prod GalQ)) :
    ReadsMeasures (finiteSystem a) (coverQuotient h) x spot ν ↔
      ν = C.measure spot := by
  let B := (presents_completions a x).some
  rw [finite_measures a h n B,covers_descent a b r m l C B]
  rfl

theorem measures_unique (a : φ.PresentsCover N α) (h : CoversGal N γ)
    (n : x.IsOver spot) (B C : x.Completion) : B.measure spot = C.measure spot :=
  (lie_measures a h n C _).mp ((lie_measures a h n B _).mpr rfl)

end Layer

end ReturnComparison.Gaussian
