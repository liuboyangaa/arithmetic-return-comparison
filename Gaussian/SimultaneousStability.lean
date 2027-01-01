import Gaussian.ArithmeticProbes

/-! No common splitting over the algebraic primes, equality of
Galois projections, or alignment of operators is an input. -/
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

theorem simultaneous_stability
    (s : Spread Θ Θ.primes) (h : Conductors.Matches γ R.curve)
    (G : Arith Ω) (e : G.Θ = Θ.map R.ext.weak)
    (k : HasCurve (Θ.map R.ext.weak)) :
    ∃ a : GalQ, ∀ A : Zones Ω, Fits G.W A → ∀ p : Nat.Primes,
      A.primes.ord p =ᵐ[volume] R.curve.ord p ∧
        Stable (Scalars.twisted γ a) R.curve A p := by
  obtain ⟨r,M,t,f⟩ := arithmetic_probes G e k
  obtain ⟨a,g⟩ := common_readout r s h t
  refine ⟨a,fun A m p => ?_⟩
  have d : A.primes.div p = (R.ext.weak.primes Θ.primes).div p := by
    rw [m.primes]
    have u := e ▸ G.primes_eq
    exact congrArg (fun P : PrimeDivisors Ω Nat.Primes => P.div p) u.symm
  have l : A.primes.ord p =ᵐ[volume] R.curve.ord p := by
    have := Zeros.riemann Main.riemann
    have := Crossings.arith h.arithmetic
    exact (congrArg order d).eventuallyEq.trans (s.ord_eq R p)
  exact ⟨l,g A p l (f A m p)⟩

end Independent

end ReturnComparison.Gaussian
