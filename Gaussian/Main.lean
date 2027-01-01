import Gaussian.Curve
import Gaussian.Pole
import Gaussian.Inertia

/-! Gaussian source-level results.

No first mark, conductor setting, Riemann class, Galois surjectivity,
pointwise support or equality of local return groups is an input to
the unmarked result. The tensor side is a separate first-slice interface.
-/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory ShtukaTheory.ModelOverPrimes MeasureTheory
open GaussianFoundations
open GaussianFoundations.Motives.Conductors (Matches)

variable {Z : Flow} {L : Lin} [World L] [Sheaves L] [Places L]
  {c : GaussianFoundations.Curve L Z} [MovingDivisors c] [Graphs c] [GraphBoxes c]
  {γ : Z →ₜ* GalQ}

theorem gaussian_return (h : Matches γ c) (p : Nat.Primes) :
    ∀ᵐ x ∂curveLaw c p, ∃! v : AlgebraicPrime, Realizes γ c x p v := by
  have := Zeros.riemann Main.riemann
  obtain ⟨_, data⟩ := h.setting c.crosses_total
  exact unique_place_ae data h.arithmetic (matches_onto h) p

theorem zone_criterion (h : Matches γ c) (A : Zones L) (p : Nat.Primes)
    (same : A.primes.ord p =ᵐ[volume] c.ord p) :
    Stable γ c A p ↔ ∀ᵐ x ∂curveLaw c p, Realizes γ c x p (mark A p x) := by
  have := Zeros.riemann Main.riemann
  obtain ⟨_, data⟩ := h.setting c.crosses_total
  exact stable_iff data h.arithmetic (matches_onto h) A p same

theorem compare_at_prime (h : Matches γ c) (p : Nat.Primes) :
    ∀ᵐ x ∂curveLaw c p, ∃! v : AlgebraicPrime,
      Realizes γ c x p v ∧
      ∀ N : Marked GalQ (Real.log p), (∀ g, g ∈ slice N.returns 1 ↔ v.IsFrob g) →
        atPlace γ c x p = N.returns ∧ (c.stab x).map (motion γ) = N.H.map N.q ∧
        ∃! E : (Z ⧸ reduced (motion γ) (c.stab x)) ≃ₜ N.orbit,
          Intertwines (motion γ) N.q (c.stab x) N.H E := by
  filter_upwards [gaussian_return h p] with x hx
  obtain ⟨v, label, only⟩ := hx
  exact ⟨v, ⟨label, whole_orbit (matches_onto h) label⟩, fun _ hv => only _ hv.1⟩

end ReturnComparison.Gaussian
