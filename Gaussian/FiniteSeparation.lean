import Gaussian.FiniteFit

/-! Uniform finite separation over arbitrary extensions, matrix
systems and changes of the marking. -/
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

theorem base_test (B : Base) : FiniteFit B.zones ↔ RationalFrame B.zones ∧ ExactBase B := by
  have := B.ground.large
  exact finite_fit_iff B.spread B.tied

omit [Places Ω] [Sheaves Ω] in
theorem finite_separation (d : ¬ FiniteFit A) :
    ∃ (S : Finset Test) (ε : ℝ), 0 < ε ∧
      ∀ (T : Trial A) (b : GalQ), ∃ t ∈ S, ε ≤ T.loss b t := by
  unfold FiniteFit at d
  push Not at d
  exact d

theorem weak_gap (s : Spread Θ Θ.primes) (h : Tied A R.curve γ)
    (frame : RationalFrame A) (p : Nat.Primes) (hp : 5 ≤ p.val) :
    ∃ B : Zones Ω, B.primes = A.primes ∧ Tied B R.curve γ ∧
      Nonempty (Trial B) ∧ ¬ Stable γ R.curve B p ∧
      ∃ (S : Finset Test) (ε : ℝ), 0 < ε ∧
        ∀ (T : Trial B) (b : GalQ), ∃ t ∈ S, ε ≤ T.loss b t := by
  obtain ⟨B,e,t,f,-⟩ := weak_insufficient h p hp
  have n := f γ t
  refine ⟨B,e,t,frame_iff.mp ?_,n,finite_separation (fun k =>
    n ((exact_of_finite_fit s t k p).2))⟩
  unfold RationalFrame at *
  rwa [e]

end Independent
end ReturnComparison.Gaussian
