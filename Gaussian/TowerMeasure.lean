import Gaussian.TowerBasis

/-! Uniqueness on the inverse limit for genuine completion measures.
Rival extensions need no finiteness or regularity hypothesis. -/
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

variable {a : φ.PresentsCover N α} {I : Type*} (J : I → Layer a) (q : Onto Z Y)

def ReadsMeasures (x : α.Place) (spot : Spot) (ν : Measure Y) : Prop :=
  ν {1} = 0 ∧ ∀ (j : I) (A : ((J j).read x).Completion) (U : Set Y) (V : Set (J j).group),
    IsOpen V → 1 ∉ V → q ⁻¹' U = (J j).proj ⁻¹' V → ν U = A.measure spot V

def outside (μ : Measure Z) : Measure Y := (μ.map q).restrict {1}ᶜ

theorem reads_outside (B : x.Completion) (spot : Spot) :
    ReadsMeasures J q x spot (outside q (B.measure spot)) := by
  constructor
  · simp [outside]
  intro j A U V o n e
  obtain ⟨b,c⟩ := obs_open J q (U := U) ⟨j,V,o,n,e⟩
  rw [outside,Measure.restrict_eq_self _ (show U ⊆ {1}ᶜ by simpa using c),
    Measure.map_apply (show Measurable q from q.hom.continuous.measurable) b.measurableSet,e]
  exact (descend_off_one a (J j).source (J j).restricts (J j).agrees ((J j).lies x)
    A B spot o.measurableSet n).symm

theorem unique_outside [Nonempty I] (d : DirectedFields J) (k : Separates J q)
    (A : Cone.Arithmetic α κ) (n : x.IsOver spot) (B : x.Completion) (ν : Measure Y) :
    ReadsMeasures J q x spot ν ↔ ν = outside q (B.measure spot) := by
  have r := reads_outside J q B spot
  refine ⟨fun b => Eq.symm ?_,fun e => e.symm ▸ r⟩
  refine (observation_basis J q d k).determines ?_ r.1 b.1 ?_
  · intro K c l
    obtain ⟨_,_,s,_,e⟩ := A.exists_splits n B
    rw [outside,Measure.restrict_eq_self _ (show K ⊆ {1}ᶜ by simpa using l),
      Measure.map_apply (show Measurable q from q.hom.continuous.measurable) c.measurableSet,← e]
    exact s.finite _ (q.isProperMap.isCompact_preimage c)
      (by change q.hom 1 ∉ K; rwa [map_one])
  · rintro U ⟨j,V,o,f,e⟩
    let C := (presents_completions (J j).source ((J j).read x)).some
    exact (r.2 j C U V o f e).trans (b.2 j C U V o f e).symm

end Layer

end ReturnComparison.Gaussian
