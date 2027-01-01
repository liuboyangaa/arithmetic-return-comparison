import Gaussian.SeparateCost
import Gaussian.IsolatedValues
import Gaussian.RationalLower

/-! Compare without a common matrix presentation. The two readings
are pulled to the trial's own world. No normalization is chosen
independently at each prime. -/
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

def Trial.distance (T : Trial A) (keepArch : Bool) (b : GalQ) (x : Qbar) : ℝ :=
  ddeg |T.f.div (A.div (profile keepArch x)) - T.C.div (profile keepArch (b x))|

omit [Sheaves Ω] [Places Ω] in
theorem Trial.distance_pow (T : Trial A) (d : Bool) (b : GalQ) (n : x ≠ 0) (m : ℕ) :
    T.distance d b (x^m) = m * T.distance d b x := by
  have l := (map_ne_zero_iff b b.injective).mpr n
  rw [distance,distance,map_pow,div_profile_pow _ _ n,div_profile_pow _ _ l,
    map_nsmul,← nsmul_sub,abs_multiple,map_nsmul,nsmul_eq_mul]

omit [Sheaves Ω] [Places Ω] in
theorem Trial.full_distance (T : Trial A) (b : GalQ) (n : x ≠ 0) (M : Mx A)
    (H : Mx T.C) :
    T.distance true b x = 2 * distortion (matrixRuleMap M T.f) H x (b x) := by
  rw [distance,full_profile,full_profile,← distortion_abs (matrixRuleMap M T.f) H b n]
  rfl

omit [Sheaves Ω] [Places Ω] in
theorem Trial.loss_bound (T : Trial A) (d : Bool) (b : GalQ) {t : Test}
    (sp : SplitsTest x t) (n : x ≠ 0) {c : ℝ}
    (lo : ∀ u v, logSize x u ≠ logSize x v → c ≤ |logSize x u - logSize x v|)
    (e : Same (T.f.div (A.primes.div t.p)) (T.C.primes.div t.p)) :
    c * T.loss b⁻¹ t ≤ T.distance d b x :=
  separated_bound (A := zonesMap A T.f) (C := T.C) b sp lo e
    (signed_at _ d n _) (signed_at _ d ((map_ne_zero_iff b b.injective).mpr n) _)

end Independent
end ReturnComparison.Gaussian
