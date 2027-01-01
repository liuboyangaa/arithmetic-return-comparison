import Gaussian.CofiniteClass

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

open Set
variable [Sheaves Ω] [Places Ω] [Integers.Large L] [Sheaves L] [Places L]
    {R : Realisation N Ω} {P : Lin} [World P] [Sheaves P] [Places P]
    {f : Ext Ω P} {K : Cover (Θ.map (f.comp R.ext).weak) Y} {q : Y →ₜ* Z}


open GaussianFoundations.Large (Same)
variable {A : Zones Ω}


omit [Integers.Large L] in
theorem exceptional_primes [G : Arith P] (f : Ext Ω P)
    (s : Spread Θ Θ.primes) (d : (Θ.map (f.comp R.ext).weak).A = G.Θ.A) :
    ∀ p, Same (G.Θ.primes.div p) ((f.comp R.ext).weak.primes Θ.primes |>.div p) :=
  rational_all (spread_same (spread_map s (f.comp R.ext)) (family_same d))

omit [Sheaves P] [Places P] in
theorem recover_orders (s : Spread Θ Θ.primes) (h : Conductors.Matches γ R.curve)
    (f : Ext Ω P) (G : Arith P) (k : Fits G.W (zonesMap A f))
    (p : Nat.Primes)
    (l : Same (G.Θ.primes.div p) ((f.comp R.ext).weak.primes Θ.primes |>.div p)) :
    A.primes.ord p =ᵐ[volume] R.curve.ord p := by
  have := Zeros.riemann Main.riemann
  have := Crossings.arith h.arithmetic
  rw [G.primes_eq] at l
  change Same (G.W.splitting.div p) _ at l
  rw [← k.primes] at l
  exact ((same_iff (A.primes.div_nonneg p) ((R.ext.weak.primes Θ.primes).div_nonneg p)).mp
    ((Same.div_iff f).mp l)).trans (s.ord_eq R p)

end Independent
end ReturnComparison.Gaussian
