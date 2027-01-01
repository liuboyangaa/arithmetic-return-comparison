import Gaussian.UpperPartition
import Gaussian.LowerExclusion
import Gaussian.JointBound

/-! There is no loss in quantitative descent on clopen prime tests.
Both sides are defined on the original input systems. -/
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
    {R : Realisation N Ω} {P : Lin} [World P] [Sheaves P] [Places P]
    {f : Ext Ω P} {K : Cover (Θ.map (f.comp R.ext).weak) Y} {q : Y →ₜ* Z}


open GaussianFoundations.Large (Same)
variable {A : Zones Ω}


open ShtukaTheory (AlgebraicPrime)
open scoped ENNReal
variable {p : Nat.Primes} {B : Set AlgebraicPrime} {C : Zones P}

def Balance (R : Realisation N Ω) (γ : Z →ₜ* GalQ) (f : Ext Ω P) (C : Zones P) : Prop :=
  ∀ p : Nat.Primes, ∀ B : Set AlgebraicPrime, AlgebraicPrime.LocConst (· ∈ B) →
    ∀ (D : PrimeDivisors Ω Nat.Primes) (V : Ω.Div), 0 ≤ V → V ≤ D.div p →
      Same (D.div p) ((R.ext.weak.primes Θ.primes).div p) →
      weight V (misses R.ext N (markedBand γ p B)) =
        ENNReal.ofReal (shortfall (f.div V) (C.div (oneOn p B)))

variable [Integers.Large P] {Ψ : Integers.Theta P} {M : Cover Ψ (.prod GalQ)}

theorem joint_equality (f : Ext Ω P)
    (d : SameField (Θ.map (f.comp R.ext).weak) Ψ)
    (w : ∀ p, Same (Ψ.primes.div p) ((f.comp R.ext).weak.primes Θ.primes |>.div p))
    (r : Periods Ψ) (s : Spread Θ Θ.primes)
    (h : Conductors.Matches γ R.curve) (m : TrueFrobenius M)
    (v : ∀ p, Same (Ψ.primes.div p) (C.primes.div p)) (sel : ∀ p, SelectsOn C M p) :
    ∃ a : GalQ, Balance R (Scalars.twisted γ a) f C := by
  obtain ⟨a,j⟩ := joint_bound f d w r s h m v sel
  refine ⟨a,fun p B c D V y b eq => le_antisymm (j p B c D V y b) ?_⟩
  have k : Same (f.div (D.div p)) (C.primes.div p) :=
    ((Same.div_iff f).mpr eq).trans ((w p).symm.trans (v p))
  have u : order (f.div V) ≤ᵐ[volume] C.primes.ord p :=
    (order_le_of_le (f.div_nonneg y) (f.div_mono b)).trans
      ((same_iff (f.div_nonneg (D.div_nonneg p)) (C.primes.div_nonneg p)).mp k).le
  have o : order V ≤ᵐ[volume] (R.ext.weak.primes Θ.primes).ord p :=
    (order_le_of_le y b).trans ((same_iff (D.div_nonneg p)
      ((R.ext.weak.primes Θ.primes).div_nonneg p)).mp eq).le
  refine ENNReal.le_of_add_le_add_right
    (show ENNReal.ofReal (shortfall (f.div V) (C.div (oneOn p Bᶜ))) ≠ ⊤ from
      ENNReal.ofReal_ne_top) ?_
  rw [← ENNReal.ofReal_add (shortfall_nonneg ..) (shortfall_nonneg ..),
    cost_complement (f.div_nonneg y) u c,f.divisorDegree_div]
  exact (no_overlap s (conjugate_matches h (Scalars.twisted_eq γ a)) y o B).trans
    (add_le_add le_rfl (j p Bᶜ (c.map Not) D V y b))

end Independent
end ReturnComparison.Gaussian
