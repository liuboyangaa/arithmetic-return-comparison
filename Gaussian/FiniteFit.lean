import Gaussian.OneAlignment
import Gaussian.RiskCriterion

/-! A finite approximation theorem involving no reference choice
of an upper Galois projection or agreement of marked divisors. -/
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

def Accurate (γ : Z →ₜ* GalQ) (R : Realisation N Ω) (A : Zones Ω) : Prop :=
  ∀ p, A.primes.ord p =ᵐ[volume] R.curve.ord p ∧ Stable γ R.curve A p

theorem exact_of_finite_fit (s : Spread Θ Θ.primes) (h : Tied A R.curve γ)
    (k : FiniteFit A) : Accurate γ R A := by
  have := Zeros.riemann Main.riemann
  have := Crossings.arith h.isMatch.arithmetic
  have e (p) := ((same_iff (A.primes.div_nonneg p)
    ((R.ext.weak.primes Θ.primes).div_nonneg p)).mp (rational_tests s h k p)).trans (s.ord_eq R p)
  obtain ⟨a,n⟩ := one_alignment s h k
  have r := (stable_risk s h.isMatch e a).mp n
  have m := conjugate_matches h.isMatch (Scalars.twisted_eq γ a)
  have b := tied_unique h (exact_tied h m (fun p _ => r p))
  rw [b]
  exact fun p => ⟨e p,r p⟩

theorem all_trials (s : Spread Θ Θ.primes) (h : Tied A R.curve γ)
    (u : Accurate γ R A) (T : Trial A) : ∃ b : GalQ, ∀ t, T.loss b t = 0 := by
  have := Zeros.riemann Main.riemann
  have := Crossings.arith h.isMatch.arithmetic
  have e (p) := (same_iff (A.primes.div_nonneg p)
    ((R.ext.weak.primes Θ.primes).div_nonneg p)).mpr ((u p).1.trans (s.ord_eq R p).symm)
  obtain ⟨a,j⟩ := (T.control s h).2
  have i : Scalars.twisted γ 1 = γ := by ext z; simp [twist_apply]
  have n := (stable_risk s h.isMatch (fun p => (u p).1) 1).mpr
    (by rw [i]; exact fun p => (u p).2)
  refine ⟨a⁻¹,fun t => ?_⟩
  rw [Trial.loss,loss_eq j e,inv_mul_cancel]
  exact n t

theorem finite_fit_iff (s : Spread Θ Θ.primes) (h : Tied A R.curve γ) :
    FiniteFit A ↔ RationalFrame A ∧ Accurate γ R A := by
  constructor
  · intro k
    obtain ⟨T,_⟩ := k ∅ 1 one_pos
    exact ⟨frame_iff.mpr ⟨T⟩,exact_of_finite_fit s h k⟩
  · rintro ⟨x,u⟩ S ε e
    obtain ⟨T⟩ := frame_iff.mp x
    obtain ⟨a,m⟩ := all_trials s h u T
    exact ⟨T,a,fun t _ => (m t).trans_lt e⟩

end Independent
end ReturnComparison.Gaussian
