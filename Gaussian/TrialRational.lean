import Gaussian.FiniteTrials
import Gaussian.ComparePrices

/-! Coarse rational comparison and the cost of an unmarked test
do not involve any preselected auxiliary label. -/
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

theorem Trial.control (s : Spread Θ Θ.primes) (h : Tied A R.curve γ) (T : Trial A) :
    RationalFit R T.f T.C ∧ ∃ a : GalQ, Balance R (Scalars.twisted γ a) T.f T.C := by
  apply arithmetic_balance s h.isMatch T.f T.G _ T.fits
  have := Zeros.riemann Main.riemann
  have := Crossings.arith h.isMatch.arithmetic
  filter_upwards [T.cofinite_eq,show ∀ᶠ p : Nat.Primes in cofinite, 5 ≤ p.val from
    (Set.finite_Iio 5).preimage Subtype.val_injective.injOn |>.subset
      (fun _ h => lt_of_not_ge h)] with p e b
  rw [← T.prime p]
  refine Same.trans ?_ e
  apply (Same.div_iff T.f).mpr
  exact (same_iff ((R.ext.weak.primes Θ.primes).div_nonneg p) (A.primes.div_nonneg p)).mpr
    ((s.ord_eq R p).trans (h.ord_eq p b).symm)

omit [Sheaves Ω] [Places Ω] in
theorem Trial.whole (T : Trial A) (b : GalQ) (p : Nat.Primes) :
    T.loss b (Test.whole p) = shortfall (T.f.div (A.primes.div p)) (T.C.primes.div p) := by
  unfold loss cost Test.div
  simp only [Test.move,Test.whole,preimage_univ,oneOn_univ]
  rfl

theorem rational_tests (s : Spread Θ Θ.primes) (h : Tied A R.curve γ)
    (k : FiniteFit A) (p : Nat.Primes) :
    Same (A.primes.div p) ((R.ext.weak.primes Θ.primes).div p) := by
  apply (shortfall_zero ((A.primes.divisorDegree_div p).trans
    ((R.ext.weak.primes Θ.primes).divisorDegree_div p).symm)).mp
  apply le_antisymm _ (shortfall_nonneg ..)
  by_contra! pos
  obtain ⟨T,b,l⟩ := k {Test.whole p} _ pos
  have y := l (Test.whole p) (Finset.mem_singleton_self _)
  rw [T.whole,shortfall_congr _ ((T.control s h).1 p),shortfall_map] at y
  exact (lt_irrefl _ y)

end Independent
end ReturnComparison.Gaussian
