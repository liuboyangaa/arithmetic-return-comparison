import Gaussian.ScalarFit
import Gaussian.ArithmeticWitness

/-! Non-vacuous uniform separation. A trial with its own matrix
action exists whenever the unmarked frame exists. -/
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

omit [Sheaves Ω] [Places Ω] in
theorem matrix_frame (h : RationalFrame A) : ∃ T : Trial A, Nonempty (Mx T.C) := by
  obtain ⟨P,_,f,G,d⟩ := h
  let : Arith P := G
  obtain ⟨Q,_,_,g,C,m,k⟩ := zone_extension G
  refine ⟨⟨Q,g.comp f,Arith.map g,C,k,?_⟩,m⟩
  filter_upwards [d] with p e
  rw [k.primes]
  rw [G.primes_eq] at e
  exact (Same.div_iff g).mpr e

theorem matrix_gap (s : Spread Θ Θ.primes) (h : Tied A R.curve γ)
    (d : ¬ Accurate γ R A) :
    ∃ (x : Qbar) (ε : ℝ), x ≠ 0 ∧ 0 < ε ∧
      ∀ (T : Trial A) (M : Mx A) (H : Mx T.C) (b : GalQ) (m : ℕ),
      m * ε ≤ distortion (matrixRuleMap M T.f) H (x^m) (b (x^m)) := by
  obtain ⟨x,ε,n,l,a⟩ := uniform_powers s h (fun k => d (exact_of_finite_fit s h k))
  refine ⟨x,ε/2,n,half_pos l,fun T M H b m => ?_⟩
  have k := a T true b m
  rw [T.full_distance b (pow_ne_zero m n) M H] at k
  linarith

theorem absolute_separation (p : Nat.Primes) (hp : 5 ≤ p.val) :
    ∃ B : Base, IsAbsolute B.E.toCover ∧ ExactBase B ∧ ScalarFit B.zones ∧
      ∃ A : Zones B.L, A.primes = B.zones.primes ∧ Tied A B.R.curve B.E.galois ∧
        (∃ T : Trial A, Nonempty (Mx T.C)) ∧ ¬ Stable B.E.galois B.R.curve A p ∧
        ∃ (x : Qbar) (ε : ℝ), x ≠ 0 ∧ 0 < ε ∧ ∀ (T : Trial A)
          (d : Bool) (b : GalQ) (m : ℕ), m * ε ≤ T.distance d b (x^m) := by
  obtain ⟨B,j,e,f,-⟩ := absolute_finite_fit
  have := B.ground.large
  have q := (base_test B).mp f
  obtain ⟨A,o,t,y,k,-⟩ := weak_gap B.spread B.tied q.1 p hp
  exact ⟨B,j,e,(base_scalars B).mpr q,A,o,t,matrix_frame (frame_iff.mpr y),k,
    uniform_powers B.spread t (fun r => k ((exact_of_finite_fit B.spread t r p).2))⟩

end Independent
end ReturnComparison.Gaussian
