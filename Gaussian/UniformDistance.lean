import Gaussian.TrialDistance

/-! A single algebraic witness excludes arbitrarily close matching
across all extensions and conjugates, in both height conventions. -/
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
open Scalars
variable {x : Qbar}

theorem price_of_prime (s : Spread Θ Θ.primes) (h : Tied A R.curve γ)
    (T : Trial A) (p : Nat.Primes) :
    shortfall (T.f.div (A.primes.div p)) (T.C.primes.div p) =
      shortfall (A.primes.div p) ((R.ext.weak.primes Θ.primes).div p) := by
  rw [shortfall_congr _ ((T.control s h).1 p),shortfall_map]

theorem uniform_distance (s : Spread Θ Θ.primes) (h : Tied A R.curve γ)
    (fail : ¬ FiniteFit A) :
    ∃ (x : Qbar) (ε : ℝ), x ≠ 0 ∧ 0 < ε ∧
      ∀ (T : Trial A) (d : Bool) (b : GalQ), ε ≤ T.distance d b x := by
  by_cases e : ∀ p, Same (A.primes.div p) ((R.ext.weak.primes Θ.primes).div p)
  · obtain ⟨S,r,l,bad⟩ := finite_separation fail
    obtain ⟨x,n,j⟩ := split_tests S
    obtain ⟨c,g,m⟩ := isolated_values n
    refine ⟨x,c*r,n,mul_pos g l,fun T d b => ?_⟩
    obtain ⟨t,i,k⟩ := bad T b⁻¹
    refine (mul_le_mul_of_nonneg_left k g.le).trans (T.loss_bound d b (j t i) n m ?_)
    exact ((Same.div_iff T.f).mpr (e t.p)).trans ((T.control s h).1 _).symm
  push Not at e
  obtain ⟨p,q⟩ := e
  have y := (shortfall_nonneg _ _).lt_of_ne (Ne.symm
    (mt (shortfall_zero ((A.primes.divisorDegree_div p).trans
      ((R.ext.weak.primes Θ.primes).divisorDegree_div p).symm)).mp q))
  obtain ⟨x,t,n,l,f,u⟩ := rational_probe (.inr p.property)
  refine ⟨x,_,n,mul_pos l (mul_pos zero_lt_two y),fun T d b => ?_⟩
  rw [← price_of_prime s h T p,Trial.distance,f b]
  exact rational_lower (zonesMap A T.f) T.C n d l u

theorem uniform_powers (s : Spread Θ Θ.primes) (h : Tied A R.curve γ)
    (fail : ¬ FiniteFit A) :
    ∃ (x : Qbar) (ε : ℝ), x ≠ 0 ∧ 0 < ε ∧
      ∀ (T : Trial A) (d : Bool) (b : GalQ) (m : ℕ), m * ε ≤ T.distance d b (x^m) := by
  obtain ⟨x,ε,n,l,a⟩ := uniform_distance s h fail
  refine ⟨x,ε,n,l,fun T d b m => ?_⟩
  rw [T.distance_pow d b n m]
  exact mul_le_mul_of_nonneg_left (a T d b) (Nat.cast_nonneg _)

end Independent
end ReturnComparison.Gaussian
