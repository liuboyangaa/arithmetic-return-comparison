import Gaussian.ExtensionReadout

/-! Only cofinite agreement of the rational input is needed. The
exceptional primes are recovered from Spread. -/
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
    {R : Realisation N Ω} {P : Lin} [World P] [Sheaves P] [Places P] [Integers.Large P]
    {f : Ext Ω P} {K : Cover (Θ.map (f.comp R.ext).weak) Y} {q : Y →ₜ* Z}


open GaussianFoundations.Large (Same)
variable {A : Zones Ω}

def Coarse (R : Realisation N Ω) (f : Ext Ω P) (D : PrimeDivisors P Nat.Primes) : Prop :=
  ∀ᶠ p in cofinite, Same ((f.comp R.ext).weak.primes Θ.primes |>.div p) (D.div p)

omit [Integers.Large P] [Sheaves P] [Places P] in
theorem coarse_of_tied (s : Spread Θ Θ.primes) (t : Tied A R.curve γ)
    (f : Ext Ω P) (G : Arith P) (k : Fits G.W (zonesMap A f)) :
    Coarse R f G.Θ.primes := by
  have := Zeros.riemann Main.riemann
  have := Crossings.arith t.isMatch.arithmetic
  filter_upwards [show ∀ᶠ p : Nat.Primes in cofinite, 5 ≤ p.val from
    (Set.finite_Iio 5).preimage Subtype.val_injective.injOn |>.subset
      (fun _ h => lt_of_not_ge h)] with p hp
  rw [G.primes_eq]
  change Same (f.div ((R.ext.weak.primes Θ.primes).div p)) (G.W.splitting.div p)
  rw [← k.primes]
  apply (Same.div_iff f).mpr
  exact (same_iff ((R.ext.weak.primes Θ.primes).div_nonneg p) (A.primes.div_nonneg p)).mpr
    ((s.ord_eq R p).trans (t.ord_eq p hp).symm)

omit [Integers.Large P] [Sheaves Ω] [Places Ω] [Integers.Large L] [Sheaves L] [Places L] in
@[instance_reducible] def replace_theta (G : Arith P) (d : Coarse R f G.Θ.primes) : Arith P :=
  { G with Θ := rebind (Θ.map (f.comp R.ext).weak) G.Θ.primes d }

end Independent
end ReturnComparison.Gaussian
