import Gaussian.Reversal

/-! Inversion at a non-zero time and on an involutive label. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory Filter Topology Set
open GaussianFoundations
open GaussianFoundations.Motives.Conductors (Setting)
open QuaternionForms.Cone
open scoped ENNReal

variable {Z : Flow} {γ : Z →ₜ* GalQ} {κ : Measure Z}
  {D : Spot → Subgroup Z} {μ : Spot → Measure Z}
  {S : Zeros.Spectrum Z} {E : Zeros.Energy Z}
  {p : Nat.Primes} {j : ℕ} {v : AlgebraicPrime}

open QuaternionForms QuaternionForms.Translations GaussianFoundations.Laurent

variable {L : Type} [CField L] {α : Translations L Z} {o : α.Place}


open QuaternionForms.Spin
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [Scaled G]

variable {ν : Measure Z} {g : GalQ} {u : ℝ}

theorem reversal_slice (b : Reverses ν) (p : 0 < u) :
    (ν.restrict (Z.pos ⁻¹' {-u})).map Inv.inv =
    reverseWeight u • ν.restrict (Z.pos ⁻¹' {u}) := by
  have sub : Z.pos ⁻¹' {u} ⊆ Z.pos ⁻¹' Ioi 0 := preimage_mono (singleton_subset_iff.mpr p)
  have e : Inv.inv ⁻¹' (Z.pos ⁻¹' {u}) = Z.pos ⁻¹' {-u} := by ext; simp [neg_eq_iff_eq_neg]
  have m := Z.measurable_pos (measurableSet_singleton u)
  change (ν.map Inv.inv).restrict (Z.pos ⁻¹' Ioi 0) =
    (ν.restrict (Z.pos ⁻¹' Ioi 0)).withDensity (reverseWeight ∘ Z.pos) at b
  rw [← e,← Measure.restrict_map measurable_inv m,← Measure.restrict_restrict_of_subset sub,
    b,restrict_withDensity m,Measure.restrict_restrict_of_subset sub,← withDensity_const]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem m] with z h
  exact congrArg reverseWeight (show Z.pos z = u from h)

theorem negative_completion (A : Cone.Arithmetic α κ) (data : Setting E κ S γ)
    (h : o.IsOver p) (C : o.Completion) (n : 0 < j) (m : Carries γ o.D p v) :
    ((C.measure p).restrict (Z.pos ⁻¹' {-(j * Real.log p)})).map γ =
      ENNReal.ofReal (((p : ℝ) ^ j)⁻¹ * Real.log p) • (sliceKernel j v).map Inv.inv := by
  have b := reversal_slice (completion_reverses A C p)
    (mul_pos (Nat.cast_pos.mpr n) (log_prime_pos p))
  have q : reverseWeight (j * Real.log p) = ENNReal.ofReal ((p:ℝ) ^ j)⁻¹ := by
    rw [reverseWeight,Real.exp_neg,Real.exp_nat_mul,Real.exp_log
      (Nat.cast_pos.mpr p.2.pos)]
  have meas : Measurable γ := γ.continuous.measurable
  have k := congrArg (fun η : Measure Z => (η.map γ).map Inv.inv) b
  change ((((C.measure p).restrict (Z.pos ⁻¹' {-(j * Real.log p)})).map Inv.inv).map γ).map Inv.inv = ((reverseWeight (j * Real.log p) • atDegree (C.measure p) p j).map γ).map Inv.inv at k
  rw [Measure.map_map meas measurable_inv, Measure.map_map measurable_inv
      (meas.comp measurable_inv),
    show Inv.inv ∘ (γ ∘ Inv.inv) = γ from funext fun x => by simp,
    Measure.map_smul _ meas.aemeasurable,completion_exact A data h C n m,
    Measure.map_smul _ measurable_inv.aemeasurable,Measure.map_smul _ measurable_inv.aemeasurable,
    q,smul_smul,← ENNReal.ofReal_mul (by positivity)] at k
  exact k

def Reflects (ρ : Measure ℝ) : Prop :=
  (ρ.map Neg.neg).restrict (Ioi 0) = (ρ.restrict (Ioi 0)).withDensity reverseWeight

theorem colour_reverse (b : Reverses ν) (γ : Z →ₜ* GalQ) (i : g⁻¹ = g) :
    Reflects (colourTime γ ν g) := by
  have m : MeasurableSet (Z.pos ⁻¹' Ioi 0) := Z.measurable_pos measurableSet_Ioi
  have n : MeasurableSet (γ ⁻¹' {g}) := γ.continuous.measurable (measurableSet_singleton g)
  have j : Inv.inv ⁻¹' (γ ⁻¹' {g}) = γ ⁻¹' {g} := by ext; simp [inv_eq_iff_eq_inv,i]
  have a : ((ν.restrict (γ ⁻¹' {g})).map Inv.inv).restrict (Z.pos ⁻¹' Ioi 0) =
      ((ν.restrict (γ ⁻¹' {g})).restrict (Z.pos ⁻¹' Ioi 0)).withDensity
        (reverseWeight ∘ Z.pos) := by
    change (ν.map Inv.inv).restrict (Z.pos ⁻¹' Ioi 0) =
      (ν.restrict (Z.pos ⁻¹' Ioi 0)).withDensity (reverseWeight ∘ Z.pos) at b
    rw [← j,← Measure.restrict_map measurable_inv n,Measure.restrict_comm m,b,
      restrict_withDensity n,Measure.restrict_comm n,j]
  have e : Neg.neg ∘ Z.pos = Z.pos ∘ Inv.inv := by ext; simp
  rw [Reflects,colourTime,Measure.map_map measurable_neg Z.measurable_pos,e,
    ← Measure.map_map Z.measurable_pos measurable_inv,
    Measure.restrict_map Z.measurable_pos measurableSet_Ioi,a,
    Measure.restrict_map Z.measurable_pos measurableSet_Ioi,
    push_density _ Z.measurable_pos (by unfold reverseWeight; fun_prop)]

theorem reflects_ext {ρ σ : Measure ℝ} (a : Reflects ρ) (b : Reflects σ)
    (c : ρ {0} = 0) (d : σ {0} = 0)
    (e : ρ.restrict (Ioi 0) = σ.restrict (Ioi 0)) : ρ = σ := by
  have k : Neg.neg ⁻¹' Ioi (0:ℝ) = Iio 0 := by ext; simp
  have j : (ρ.map Neg.neg).restrict (Ioi 0) = (σ.map Neg.neg).restrict (Ioi 0) := by
    unfold Reflects at a b
    rw [a,b,e]
  rw [Measure.restrict_map measurable_neg measurableSet_Ioi,
    Measure.restrict_map measurable_neg measurableSet_Ioi,k] at j
  have h := congrArg (Measure.map (Neg.neg : ℝ → ℝ)) j
  rw [Measure.map_map measurable_neg measurable_neg,Measure.map_map measurable_neg measurable_neg,
    show (Neg.neg : ℝ → ℝ) ∘ Neg.neg = id from funext neg_neg,
    Measure.map_id,Measure.map_id] at h
  have z := Measure.restrict_union_congr.mpr ⟨h,e⟩
  rw [Iio_union_Ioi,Measure.restrict_eq_self_of_ae_mem (s := ({0} : Set ℝ)ᶜ) (measure_eq_zero_iff_ae_notMem.mp c),
    Measure.restrict_eq_self_of_ae_mem (s := ({0} : Set ℝ)ᶜ) (measure_eq_zero_iff_ae_notMem.mp d)] at z
  exact z

end ReturnComparison.Gaussian
