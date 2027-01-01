import Gaussian.SimultaneousStability

/-! Theta only sees the cofinite family of rational divisor classes.
Rebinding those representatives does not change the field or action. -/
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

open GaussianFoundations.Large (Same)
open GaussianFoundations.Lin.Sub
variable {D P : PrimeDivisors L Nat.Primes}

theorem distance_same {p : Nat.Primes} (h : Same (P.div p) (D.div p))
    (a : ℝ) (X Y : L.Sub Unit) :
    distAt (a • P.div p) X Y = distAt (a • D.div p) X Y := by
  have m : Same (-(a • P.div p)) (-(a • D.div p)) := by
    rw [Same,neg_sub_neg,abs_sub_comm]
    exact h.smul a
  have k : ∀ i : (Unit ⊕ Unit) ⊕ Unit, Same
      (Sum.elim (fun _ => 0) (fun _ => -(a • P.div p)) i)
      (Sum.elim (fun _ => 0) (fun _ => -(a • D.div p)) i) := by
    rintro (i|i)
    · exact Same.refl _
    · exact m
  unfold distAt lenAt
  rw [Same.vol_eq k,map_smul,map_smul,P.divisorDegree_div,D.divisorDegree_div]

def rebind (Θ : Integers.Theta L) (D : PrimeDivisors L Nat.Primes)
    (s : ∀ᶠ p in cofinite, Same (Θ.primes.div p) (D.div p)) : Integers.Theta L where
  primes := D
  A := Θ.A
  uniformContinuous := Θ.uniformContinuous
  ht_le := Θ.ht_le
  exists_ne := Θ.exists_ne
  congruent := by
    obtain ⟨C,l⟩ := Θ.congruent
    refine ⟨C,fun h b => ?_⟩
    filter_upwards [s,l h b] with p e u t j n
    rw [← distance_same e]
    exact u _ _ n

end Independent

end ReturnComparison.Gaussian
