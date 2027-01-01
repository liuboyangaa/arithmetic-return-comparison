import Gaussian.ReturnsDown
import Gaussian.RationalComplete

/-! Changing the list of divisors without changing the theta family
preserves absolute covers and the Frobenius test. -/
noncomputable section
namespace ReturnComparison.Gaussian
open AbelianMotives AbelianMotives.BaseExistence₄
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives
open GaussianFoundations.Integers (Cover Realisation placesOver)
open MeasureTheory Filter LanglandsGroupTheory Topology
open ShtukaTheory.ModelOverPrimes
open Grand (Arith thetaCode matrices)
open Maass RankTwoForms.Planes
open GaussianFoundations.Motives.GaloisCurveConstruction
open GaussianFoundations.Galois
open GaussianFoundations.Integers.Absolute
namespace Independent
variable {L Ω : Lin} [World L] [World Ω] {Z Y : Flow} {Θ : Integers.Theta L}
    {N : Cover Θ Z} {φ : Ext L Ω} {J : Cover (Θ.map φ.weak) Y}
    {γ : Z →ₜ* ShtukaTheory.GalQ}


open GaussianFoundations.Large (Same)
variable {Φ Ψ : Integers.Theta Ω} {U : Cover Ψ Y}

theorem family_same (h : Φ.A = Ψ.A) : SameField Φ Ψ := by
  refine ⟨?_,fun u t => ?_⟩
  · unfold Integers.Theta.field
    rw [h]
  · rw [← h]
    exact Φ.cover.act_theta u t

theorem swap_absolute (e : SameField Ψ Φ) (h : IsAbsolute U) :
    IsAbsolute (e.cover U) := by
  change IsClosure Φ.field U.field
  rw [e.field]
  exact h

theorem swap_readout (e : SameField Ψ Φ) {δ : Y →ₜ* GalQ} (h : CoversGal U δ) :
    CoversGal (e.cover U) δ := by
  intro V o
  filter_upwards [h V o] with p r y m
  exact r y ⟨m.pos,m.point⟩

variable [Sheaves Ω] [Places Ω]

theorem same_law {D D' : PrimeDivisors Ω Nat.Primes} {p : Nat.Primes}
    (h : Same (D.div p) (D'.div p)) : placesOver D p = placesOver D' p :=
  withDensity_congr_ae (((same_iff (D.div_nonneg p) (D'.div_nonneg p)).mp h).mono
    fun _ v => congrArg ENNReal.ofReal v)

variable [Integers.Large Ω]
theorem swap_steps (e : SameField Ψ Φ) (r : Periods Ψ)
    (h : ∀ p, Same (Ψ.primes.div p) (Φ.primes.div p)) (U : Cover Ψ Y) (p : Nat.Primes) :
    ∀ᵐ v ∂placesOver Φ.primes p, ∃ y ∈ (e.cover U).act.periods v,
      LanglandsGroupTheory.IsFrobenius (e.cover U) p y := by
  rw [← same_law (h p)]
  filter_upwards [frobenius_above r U p] with v ⟨y,m,j⟩
  exact ⟨y,m,j.pos,j.point⟩

end Independent
end ReturnComparison.Gaussian
