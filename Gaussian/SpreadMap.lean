import Gaussian.SimultaneousStability

/-! Spread is preserved by every genuine extension of worlds. The
divisors here need not be the ones used in the theta record. -/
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

variable [Sheaves L] [Places L] [Sheaves Ω] [Places Ω]
    {D : PrimeDivisors L Nat.Primes}

theorem spread_map (s : Spread Θ D) (φ : Ext L Ω) :
    Spread (Θ.map φ.weak) (φ.weak.primes D) := by
  intro p ε h
  obtain ⟨X,Y,x,y,a,b⟩ := s p ε h
  refine ⟨fun t => φ (X t),fun t => φ (Y t),theta_mem x,theta_mem y,fun u => ?_,?_⟩
  · refine ⟨?_,?_⟩
    · rw [act_ext (Θ.map φ.weak).cover.toAbove u x]
      exact congrArg (φ ·) (a u).1
    · rw [act_ext (Θ.map φ.weak).cover.toAbove u y]
      exact congrArg (φ ·) (a u).2
  · apply steady_map φ _ b (order_nonneg _) ((integral_order (D.div_nonneg p)).trans
      (D.divisorDegree_div p))
    intro B d t l
    rw [WeakExt.primes_div,Ext.weak_div,← map_smul,Ext.lenAt_eq,
      lenAt_eq_lenMod _ (_root_.smul_nonneg l (D.div_nonneg p)) d]
    exact lenMod_congr (order_smul (D.div_nonneg p) l) _

end Independent

end ReturnComparison.Gaussian
