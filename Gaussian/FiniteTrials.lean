import Gaussian.ClopenTest
import Gaussian.ArithZones

/-! There is no return, cover, realization, or equality of marked
cuts in these inputs. The choice of a trial may vary freely with
the observations and the tolerance. -/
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
    {R : Realisation N Ω} {P : Lin} [World P]
    {f : Ext Ω P} {K : Cover (Θ.map (f.comp R.ext).weak) Y} {q : Y →ₜ* Z}


open GaussianFoundations.Large (Same)
variable {A : Zones Ω}


open ShtukaTheory (AlgebraicPrime)
open scoped ENNReal
variable {p : Nat.Primes} {B : Set AlgebraicPrime} {C : Zones P}

structure Trial (A : Zones Ω) where
  P : Lin
  [world : World P]
  f : Ext Ω P
  G : Arith P
  C : Zones P
  fits : Fits G.W C
  cofinite_eq : ∀ᶠ p in cofinite, Same (f.div (A.primes.div p)) (C.primes.div p)

attribute [instance] Trial.world

def RationalFrame (A : Zones Ω) : Prop :=
  ∃ (P : Lin) (_ : World P) (f : Ext Ω P) (G : Arith P),
    ∀ᶠ p in cofinite, Same (f.div (A.primes.div p)) (G.Θ.primes.div p)

def Trial.loss (T : Trial A) := cost A T.f T.C

def FiniteFit (A : Zones Ω) : Prop :=
  ∀ S : Finset Test, ∀ ε : ℝ, 0 < ε →
    ∃ (T : Trial A) (b : GalQ), ∀ t ∈ S, T.loss b t < ε

omit [Sheaves Ω] [Places Ω] in
theorem Trial.prime (T : Trial A) (p : Nat.Primes) :
    T.C.primes.div p = T.G.Θ.primes.div p := by
  rw [T.G.primes_eq,T.fits.primes]

omit [Sheaves Ω] [Places Ω] in
theorem frame_iff : RationalFrame A ↔ Nonempty (Trial A) := by
  constructor
  · rintro ⟨P,_,f,G,d⟩
    let : Arith P := G
    obtain ⟨Q,_,_,g,C,_,k⟩ := zone_extension G
    refine ⟨⟨Q,g.comp f,Arith.map g,C,k,?_⟩⟩
    filter_upwards [d] with p h
    rw [k.primes]
    rw [G.primes_eq] at h
    exact (Same.div_iff g).mpr h
  · rintro ⟨T⟩
    exact ⟨T.P,_,T.f,T.G,T.cofinite_eq.mono fun p h => T.prime p ▸ h⟩

end Independent
end ReturnComparison.Gaussian
