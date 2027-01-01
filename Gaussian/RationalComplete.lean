import Gaussian.SpreadMap
import Gaussian.RebindTheta

/-! From a rational comparison off a finite set recover the exceptional
fibres. Descend the divisor class after two separate realizations. -/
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
variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}

theorem rational_complete [G : Arith L] (s : Spread G.Θ D)
    (h : HasCurve G.Θ) (p : Nat.Primes) :
    Same (G.Θ.primes.div p) (D.div p) := by
  obtain ⟨F,_,_,R,_,k⟩ := exists_curve G.Θ
  let H := Arith.map R.ext
  have a := (arithmetic_probes G rfl h).1
  have b := (arithmetic_probes H rfl k).1
  have l := ord_eq_base R a b p
  have j := (arithmetic (toBase R)).primeCrossings
  have y := s.ord_eq (toBase R) p
  apply (Same.div_iff R.ext).mp
  exact (same_iff (R.ext.weak.primes G.Θ.primes |>.div_nonneg p)
    (R.ext.weak.primes D |>.div_nonneg p)).mpr (l.trans y.symm)

theorem rational_all [G : Arith L] (s : Spread G.Θ D) (p : Nat.Primes) :
    Same (G.Θ.primes.div p) (D.div p) := by
  obtain ⟨F,_,_,R,_,k⟩ := exists_curve G.Θ
  let H := Arith.map R.ext
  apply (Same.div_iff R.ext).mp
  exact rational_complete (G := H) (spread_map s R.ext) k p

end Independent

end ReturnComparison.Gaussian
