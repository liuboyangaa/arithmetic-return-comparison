import Gaussian.WeightedFailure

/-! A one-sided cost charges only the missing part of an effective
divisor. It also bounds arbitrary, possibly nonmeasurable, failures. -/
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

def shortfall (V W : Ω.Div) : ℝ := ddeg (V - V ⊓ W)

omit [Sheaves Ω] [Places Ω] in
theorem shortfall_nonneg (V W : Ω.Div) : 0 ≤ shortfall V W :=
  divisor_degree_nonneg (sub_nonneg.mpr inf_le_left)

omit [Sheaves Ω] [Places Ω] [Sheaves P] [Places P] in
theorem shortfall_map (f : Ext Ω P) (V W) :
    shortfall (f.div V) (f.div W) = shortfall V W := by
  rw [shortfall,← f.div_inf,← map_sub,f.divisorDegree_div]
  rfl

theorem weight_add (a : 0 ≤ U) (b : 0 ≤ V) : weight (U + V) = weight U + weight V := by
  unfold weight
  rw [← withDensity_add_left (measurable_order U).ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [order_add a b] with v e
  exact (congrArg ENNReal.ofReal e).trans (ENNReal.ofReal_add
    (order_nonneg U v) (order_nonneg V v))

theorem weight_ae {Q : Ω.Place → Prop} :
    (∀ᵐ v ∂weight U, Q v) ↔ ∀ᵐ v, 0 < order U v → Q v := by
  rw [weight,ae_withDensity_iff (measurable_order U).ennreal_ofReal]
  simp only [ne_eq,ENNReal.ofReal_eq_zero,not_le]

theorem weight_bound (a : 0 ≤ V) (b : 0 ≤ W) {E : Set Ω.Place}
    (h : ∀ᵐ v, 0 < order W v → v ∉ E) :
    weight V E ≤ ENNReal.ofReal (shortfall V W) := by
  have n : 0 ≤ V ⊓ W := le_inf a b
  have z : weight (V ⊓ W) E = 0 := by
    have no : ∀ᵐ v ∂weight (V ⊓ W), v ∉ E := by
      apply weight_ae.mpr
      filter_upwards [h,order_inf a b] with v k e j
      exact k (lt_of_lt_of_le j (e.le.trans (min_le_right ..)))
    simpa [ae_iff] using no
  have m : 0 ≤ V - V ⊓ W := sub_nonneg.mpr inf_le_left
  have d := weight_add m n
  rw [sub_add_cancel] at d
  rw [d,Measure.add_apply,z,add_zero,shortfall,← weight_total m]
  exact measure_mono (subset_univ _)

end Independent
end ReturnComparison.Gaussian
