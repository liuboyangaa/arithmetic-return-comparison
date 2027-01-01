import Gaussian.GeometricPeriods

/-! Exact stabilizers for original crossings, all primes. This includes the
kernel of the joint time and Galois map, invisible on arithmetic quotients. -/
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

open GaussianFoundations.Places
variable {Ω : Lin} [World Ω] [Sheaves Ω] [Places Ω]
  {R : Realisation N Ω} {u : Ω.Place} {E' : Type} [OpField E']

open Transfer
variable [Sheaves Λ] [Places Λ]

theorem spread_law {D : PrimeDivisors Λ Nat.Primes} (s : Spread Θ D)
    (R : Realisation N Ω) (p : Nat.Primes) :
    placesOver (R.ext.weak.primes D) p = curveLaw R.curve p := by
  have := Zeros.riemann Main.riemann
  have := Crossings.arith (Motives.GaloisCurveConstruction.arithmetic R)
  exact withDensity_congr_ae ((s.ord_eq R p).mono fun _ e => congrArg ENNReal.ofReal e)

theorem exact_row_periods {D : PrimeDivisors Λ Nat.Primes} (s : Spread Θ D)
    (R : Realisation N Ω) (p : Nat.Primes) :
    ∀ᵐ u ∂curveLaw R.curve p, ∀ σ, FieldPeriod R u σ ↔ σ ∈ R.curve.stab u :=
  spread_law s R p ▸ periods_ae D p R

def ExactEvaluation (φ : OpsIn L Λ) (R : Realisation N Ω) (u : Ω.Place)
    (p : Nat.Primes) (γ : Z →ₜ* GalQ) (o : α.Place) : Prop :=
  IsEvaluation φ R u p γ o ∧ R.curve.stab u = o.D

theorem exact_evaluation {D : PrimeDivisors Λ Nat.Primes} (s : Spread Θ D)
    (a : φ.PresentsCover N α) (h : CoversGal N γ) (R : Realisation N Ω)
    (p : Nat.Primes) :
    ∀ᵐ u ∂curveLaw R.curve p, ∃! o : α.Place, ExactEvaluation φ R u p γ o := by
  filter_upwards [ae_evaluation a h R p, exact_row_periods s R p] with u ⟨o,e,l⟩ k
  exact ⟨o,⟨e,e.2.2.1.antisymm fun σ m =>
    (k σ).mp (field_period_of_geometric a e.1 m)⟩,fun _ b => l _ b.1⟩

theorem base_exact_evaluation (B : AbelianMotives.Base) {L : Type} [CField L]
    {α : Translations L B.Z} {φ : OpsIn L B.L₀} (a : φ.PresentsCover B.E.toCover α)
    (p : Nat.Primes) :
    ∀ᵐ u ∂curveLaw B.R.curve p, ∃! o : α.Place,
      ExactEvaluation φ B.R u p B.E.galois o := by
  have := B.ground.large
  exact exact_evaluation B.spread a ((cover_iff B.R).mpr B.tied.isMatch) B.R p

end ReturnComparison.Gaussian
