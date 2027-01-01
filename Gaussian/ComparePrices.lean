import Gaussian.Shortfall

/-! Exact cost identities for unmarked divisors. -/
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

omit [Sheaves Ω] [Places Ω] in
theorem same_degree (e : Same U V) : ddeg U = ddeg V := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact (divisor_degree_mono (le_abs_self (U-V))).trans e.le |>.antisymm
    (neg_nonpos.mp (by rw [← map_neg];exact (divisor_degree_mono (neg_le_abs _)).trans e.le))

omit [Sheaves Ω] [Places Ω] in
theorem shortfall_congr (U : Ω.Div) (e : Same V W) :
    shortfall U V = shortfall U W := by
  apply same_degree
  exact e.of_le (Same.refl U) fun _ => by simp; grind

omit [Sheaves Ω] [Places Ω] in
theorem twice_shortfall (e : ddeg V = ddeg W) : ddeg |V - W| = 2 * shortfall V W := by
  have b : |V - W| = V - V ⊓ W + (W - V ⊓ W) := by
    ext i
    simp
    grind
  rw [b,map_add,shortfall,map_sub,map_sub,e]
  ring

omit [Sheaves Ω] [Places Ω] in
theorem shortfall_zero (e : ddeg V = ddeg W) :
    shortfall V W = 0 ↔ Same V W := by
  rw [Same,twice_shortfall e]
  simp

end Independent
end ReturnComparison.Gaussian
