import Gaussian.ProjectsStab
import Gaussian.OneWitness

/-! Equality of the projected Frobenius germs uses only the rational
periods and the full stabilizer comparison for realized rows. -/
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

variable [Sheaves Ω] [Places Ω] [Integers.Large Ω] [Integers.Large L] [Sheaves L] [Places L]
    {R : Realisation N Ω} {K : Cover (Θ.map R.ext.weak) Y} {q : Y →ₜ* Z}

theorem readout_up (c : Contains R.ext N K) (a : ∀ y, LiesAbove R.ext N K y (q y))
    (r : Periods (Θ.map R.ext.weak)) (s : Spread Θ Θ.primes)
    (h : Conductors.Matches γ R.curve) :
    CoversGal K (γ.comp q) := by
  apply one_witness
  intro p
  have := Zeros.riemann Main.riemann
  have := positive_law h.arithmetic p
  have j := frobenius_above r K p
  change ∀ᵐ v ∂placesOver (R.ext.weak.primes Θ.primes) p, _ at j
  have k := projects_stab c a p
  rw [spread_law s R p] at j k
  obtain ⟨v,⟨y,m,d⟩,l,w,b,_⟩ := (j.and (k.and (gaussian_return h p))).exists
  refine ⟨y,d,(ShtukaTheory.AlgebraicPrime.isFrobenius_iff p.property).mpr
    ⟨w,b.1,first_of_realizes b _ (l y m) ((a y).1.trans d.pos)⟩⟩

end Independent

end ReturnComparison.Gaussian
