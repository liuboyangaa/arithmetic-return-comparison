import Gaussian.Shortfall

/-! The two complementary upper errors have exactly the total mass,
even for a test divisor given only by its a.e. order bound. -/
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


open Set GaussianFoundations.Large
open ShtukaTheory (AlgebraicPrime)
variable [Sheaves Ω] [Places Ω] {P : Lin} [World P] [Sheaves P] [Places P]
    {A : Zones Ω} {p : Nat.Primes} {B : Set AlgebraicPrime} {U V W : Ω.Div}
open scoped ENNReal

theorem order_le_of_le (a : 0 ≤ V) (l : V ≤ W) :
    order V ≤ᵐ[volume] order W := by
  have b := order_inf a (a.trans l)
  rw [inf_eq_left.mpr l] at b
  exact b.mono fun _ h => h.le.trans (min_le_right ..)

theorem cost_complement (a : 0 ≤ V) (l : order V ≤ᵐ[volume] A.primes.ord p)
    (b : AlgebraicPrime.LocConst (· ∈ B)) :
    shortfall V (A.div (oneOn p B)) + shortfall V (A.div (oneOn p Bᶜ)) = ddeg V := by
  have k := A.div_nonneg (simple_oneOn p b) (oneOn_nonneg _ _)
  have b' : AlgebraicPrime.LocConst (· ∈ Bᶜ) := b.map Not
  have j := A.div_nonneg (simple_oneOn p b') (oneOn_nonneg _ _)
  have q : ddeg (V ⊓ A.div (oneOn p B)) + ddeg (V ⊓ A.div (oneOn p Bᶜ)) = ddeg V := by
    rw [← integral_order (le_inf a k),← integral_order (le_inf a j),← integral_order a,
      ← integral_add (integrable_order _) (integrable_order _)]
    apply integral_congr_ae
    filter_upwards [l,order_inf a k,order_inf a j,cut_eq A p b,cut_eq A p b']
      with v e m n d f
    rw [m,n]
    change min _ (cut A p B v) + min _ (cut A p Bᶜ v) = _
    rw [d,f]
    by_cases z : mark A p v ∈ B <;>
      simp [z,min_eq_left e,min_eq_right (order_nonneg V v)]
  unfold shortfall
  rw [map_sub,map_sub]
  linarith

end Independent
end ReturnComparison.Gaussian
