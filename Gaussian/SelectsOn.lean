import Gaussian.ReadoutUp
import Gaussian.FixedRow

/-! The arithmetic cover selecting a second marking need not be
a quotient of the starting cover. Compare them on a third cover. -/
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

variable {M : Cover (Θ.map R.ext.weak) (.prod GalQ)} {t : Onto Y (.prod GalQ)}
    {A : Zones Ω} {δ : Z →ₜ* GalQ}

def SelectsOn {Ψ : Integers.Theta Ω} (A : Zones Ω)
    (M : Cover Ψ (.prod GalQ)) (p : Nat.Primes) : Prop :=
  ∀ᵐ v ∂placesOver A.primes p, ∀ z ∈ M.act.periods v,
    (Flow.prod GalQ).pos z = Real.log p → (mark A p v).IsFrob (Flow.snd GalQ z)

theorem stable_of_above (c : Contains R.ext N K)
    (a : ∀ y, LiesAbove R.ext N K y (q y))
    (b : Restricts K M t) (k : ∀ y, Flow.snd GalQ (t y) = δ (q y))
    (r : Periods (Θ.map R.ext.weak)) (s : Spread Θ Θ.primes)
    (h : Conductors.Matches δ R.curve) (p : Nat.Primes)
    (e : A.primes.ord p =ᵐ[volume] R.curve.ord p) (f : SelectsOn A M p) :
    Stable δ R.curve A p := by
  apply first_exists h p e
  have j := lift_steps r K p
  change ∀ᵐ v ∂placesOver (R.ext.weak.primes Θ.primes) p, _ at j
  have d := projects_stab c a p
  rw [spread_law s R p] at j d
  unfold SelectsOn at f
  rw [law_eq e] at f
  filter_upwards [j,d,f] with v ⟨y,m,n⟩ u l
  exact ⟨_,u y m,k y ▸ l _ (b.period m) ((t.pos_hom y).trans n)⟩

end Independent

end ReturnComparison.Gaussian
