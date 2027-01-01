import Gaussian.Reconstruction
import Gaussian.Zones
import GaussianModel.Foundations.Motives.Crossings.PrimeLengths

/-! The same conull set works for all return times and all covers. The
independently defined zone mark is tested by a single first-slice condition. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory ShtukaTheory.ModelOverPrimes MeasureTheory
open GaussianFoundations GaussianFoundations.Crossings
open GaussianFoundations.Integers (placesOver)
open GaussianFoundations.Motives.Conductors (Setting)

variable {Z : Flow} {L : Lin} [World L] [Sheaves L] [Places L]
  {c : GaussianFoundations.Curve L Z} {γ : Z →ₜ* GalQ}
  {S : Zeros.Spectrum Z}

def curveLaw (c : GaussianFoundations.Curve L Z) [MovingDivisors c] [Graphs c]
    [GraphBoxes c] (p : Nat.Primes) : Measure L.Place :=
  volume.withDensity fun x => ENNReal.ofReal (c.ord p x)

def Stable (γ : Z →ₜ* GalQ) (c : GaussianFoundations.Curve L Z) (A : Zones L)
    (p : Nat.Primes) : Prop :=
  ∀ᵐ x ∂placesOver A.primes p, ∀ v : AlgebraicPrime, A.Selects x v →
    ∀ z ∈ c.stab x, Z.pos z = Real.log p → v.IsFrob (γ z)

variable [MovingDivisors c] [Graphs c] [GraphBoxes c]

theorem law_eq {A : Zones L} {p : Nat.Primes} (same : A.primes.ord p =ᵐ[volume] c.ord p) :
    placesOver A.primes p = curveLaw c p :=
  withDensity_congr_ae (same.mono fun _ h => congrArg ENNReal.ofReal h)

theorem law_length [Zeros.Riemann] (ar : c.Arithmetic) (p : Nat.Primes) :
    ∀ᵐ x ∂curveLaw c p, Z.HasLength (c.stab x) (Real.log p) := by
  have := arith ar
  rw [curveLaw, ae_withDensity_iff (measurable_ord c p).ennreal_ofReal]
  filter_upwards [ae_over c p] with x hx h
  exact (hx (lt_of_not_ge fun le => h (ENNReal.ofReal_of_nonpos le))).length

theorem unique_place_ae [Zeros.Riemann] (data : Setting c.square.energy c.κTotal S γ)
    (ar : c.Arithmetic) (sur : Function.Surjective γ) (p : Nat.Primes) :
    ∀ᵐ x ∂curveLaw c p, ∃! v : AlgebraicPrime, Realizes γ c x p v := by
  have ss := (withDensity_absolutelyContinuous volume
    (fun x => ENNReal.ofReal (c.ord p x))).ae_le (stabilizer_support c)
  filter_upwards [law_length ar p, ss] with x len sub
  exact unique_at_support data sur p.property len (sub p len)

theorem stable_iff [Zeros.Riemann] (data : Setting c.square.energy c.κTotal S γ)
    (ar : c.Arithmetic) (sur : Function.Surjective γ) (A : Zones L)
    (p : Nat.Primes) (same : A.primes.ord p =ᵐ[volume] c.ord p) :
    Stable γ c A p ↔ ∀ᵐ x ∂curveLaw c p, Realizes γ c x p (mark A p x) := by
  have sel := ae_mark A p
  unfold Stable
  rw [law_eq same] at sel ⊢
  constructor
  · intro a
    filter_upwards [sel, a, law_length ar p] with x k b l
    exact realizes_of_first data sur p.property l (mark_prime A p x) (b _ ((k _).mpr rfl))
  · intro a
    filter_upwards [sel, a] with x k h v hv
    rw [(k v).mp hv]
    exact first_of_realizes h

end ReturnComparison.Gaussian
