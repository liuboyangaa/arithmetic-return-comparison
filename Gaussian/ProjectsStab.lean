import Gaussian.ReturnOnTop

/-! One joint return at each row suffices. We do not assert that
restriction preserves the minimal period of every arbitrary PPoint. -/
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

variable [Sheaves Ω] [Places Ω] [Integers.Large Ω]
    {Ψ : Integers.Theta Ω} {K : Cover Ψ Y}

theorem frobenius_above (k : Periods Ψ) (K : Cover Ψ Y) (p : Nat.Primes) :
    ∀ᵐ v ∂placesOver Ψ.primes p, ∃ y ∈ K.act.periods v,
      LanglandsGroupTheory.IsFrobenius K p y := by
  obtain ⟨q,r⟩ := exists_restricts K Ψ.cover K.le
  filter_upwards [lift_steps k K p,k p] with v ⟨y,m,t⟩ h
  refine ⟨y,m,t,_,_,Maass.Legs.CoverPoint.place K v,m,Integers.log_prime_pos p,⟨y,m,t⟩,
    fun z b => ?_⟩
  obtain ⟨n,d⟩ := (h (Y.pos z)).mp ⟨q z,r.period b,q.pos_hom z⟩
  exact ⟨n,by simpa using d.symm⟩

variable [Integers.Large L] [Sheaves L] [Places L]
    {R : Realisation N Ω} {K' : Cover (Θ.map R.ext.weak) Y} {q : Y →ₜ* Z}

omit [Integers.Large Ω] in
theorem projects_stab (c : Contains R.ext N K') (a : ∀ y, LiesAbove R.ext N K' y (q y))
    (p : Nat.Primes) :
    ∀ᵐ v ∂placesOver (R.ext.weak.primes Θ.primes) p, ∀ y ∈ K'.act.periods v,
      q y ∈ R.curve.stab v := by
  filter_upwards [Transfer.periods_ae Θ.primes p R] with v m y d
  apply (m (q y)).mp
  intro ι _ X l
  rw [← (a y).2 ι X l]
  exact d ι _ (c l)

end Independent

end ReturnComparison.Gaussian
