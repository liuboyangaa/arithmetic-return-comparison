import Gaussian.FailureBound

/-! Failure of an existential compact condition, weighted by an
arbitrary subdivisor of a rational prime, can only increase upon
extension. -/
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

def weight (V : Ω.Div) : Measure Ω.Place :=
  volume.withDensity fun v => ENNReal.ofReal (order V v)

theorem weight_total (h : 0 ≤ V) : weight V univ = ENNReal.ofReal (ddeg V) := by
  unfold weight
  rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,← integral_order h]
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_order V)
    (.of_forall (order_nonneg V))).symm

theorem weight_scale (h : 0 ≤ V) {r : ℝ} (hr : 0 ≤ r) :
    weight (r • V) = ENNReal.ofReal r • weight V := by
  unfold weight
  rw [← withDensity_smul _ (measurable_order V).ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [order_smul h hr] with v e
  exact (congrArg ENNReal.ofReal e).trans (ENNReal.ofReal_mul hr)

theorem weighted_miss_le (D : PrimeDivisors Ω Nat.Primes) (p : Nat.Primes)
    (h : 0 ≤ V) (l : V ≤ D.div p) (f : Ext Ω P) {S : Set Z} (s : IsCompact S) :
    weight V (misses φ N S) ≤ weight (f.div V) (misses (f.comp φ) N S) := by
  by_cases k : 0 < ddeg V
  · obtain ⟨T,u,h0,e⟩ := AbelianMotives.BaseExistence₄.Transfer.exists_primes D h k l
    have a := miss_le (φ := φ) (N := N) T p f s
    change weight (T.div p) _ ≤ weight ((f.weak.primes T).div p) _ at a
    rw [WeakExt.primes_div,Ext.weak_div,e,map_smul,weight_scale h h0.le,
      weight_scale (f.div_nonneg h) h0.le,Measure.smul_apply,Measure.smul_apply] at a
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr h0).ne'
      ENNReal.ofReal_ne_top).mp a
  · refine (measure_mono (subset_univ _)).trans ?_
    rw [weight_total h,ENNReal.ofReal_of_nonpos (not_lt.mp k)]
    exact bot_le

end Independent
end ReturnComparison.Gaussian
