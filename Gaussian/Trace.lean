import Gaussian.Averaging

/-! The original Gaussian measure and the translated Haar model have
the same permutation traces, including on ramified non-normal layers. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory Set Finset
open GaussianFoundations (Flow)
open GaussianFoundations.Zeros (Energy Spectrum Riemann)
open GaussianFoundations.Motives.Conductors (Setting exists_fixed reciprocal_field)
open GaussianFoundations.Statement (Hecke)
open scoped Classical

variable {v : AlgebraicPrime} {Z : Flow} {E : Energy Z} {κ : Measure Z}
  {S : Spectrum Z} {γ : Z →ₜ* GalQ} {j : ℕ}

def spreadElement (hp : v.p.Prime) (j : ℕ) (y : GalQ × localInertia hp) : GalQ :=
  y.1 * (v.frob ^ j * y.2.val) * y.1⁻¹

theorem spread_cont (hp : v.p.Prime) (j : ℕ) : Continuous (spreadElement hp j) := by
  unfold spreadElement
  fun_prop

def spreadMeasure (hp : v.p.Prime) (j : ℕ) :=
  (haar.prod (inertiaHaar hp)).map (spreadElement hp j)

instance prob_spread (hp : v.p.Prime) (j : ℕ) : IsProbabilityMeasure (spreadMeasure hp j) :=
  (Measure.isProbabilityMeasure_map_iff (spread_cont hp j).measurable.aemeasurable).mpr inferInstance

theorem fixed_conj (H : Subgroup GalQ) (a g : GalQ) :
    fixedCount H (a * g * a⁻¹) = fixedCount H g := by
  symm
  unfold fixedCount
  congr 1
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (MulAction.toPerm a)
  intro x
  change g • x = x ↔ (a * g * a⁻¹) • (a • x) = a • x
  rw [mul_smul,mul_smul,inv_smul_smul]
  exact ⟨fun h => by rw [h],smul_left_cancel a⟩

theorem spread_trace (hp : v.p.Prime) (j : ℕ) (F : IntermediateField ℚ Qbar)
    [NumberField F] :
    (∫ g, fixedCount F.fixingSubgroup g ∂spreadMeasure hp j) =
      #(fixedResidues hp F j) := by
  have co : Continuous (fixedCount F.fixingSubgroup) :=
    fixed_continuous _ F.fixingSubgroup_isOpen
  have ci : Continuous (fun x => fixedCount F.fixingSubgroup (spreadElement hp j x)) := co.comp (spread_cont hp j)
  rw [spreadMeasure,integral_map (spread_cont hp j).measurable.aemeasurable
    co.aestronglyMeasurable,
    integral_prod _ (ci.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp only [spreadElement,fixed_conj,average_trace,integral_const,probReal_univ,one_smul]

theorem trace_law [Riemann] (data : Setting E κ S γ)
    (hp : v.p.Prime) (n : 0 < j) (H : Subgroup GalQ) (op : IsOpen (H : Set GalQ)) :
    (∫ g, fixedCount H g ∂(atDegree κ v.p j).map γ) =
      ∫ g, fixedCount H g ∂(ENNReal.ofReal (Real.log v.p) • spreadMeasure hp j) := by
  obtain ⟨F, _, rfl⟩ := exists_fixed op
  have co : Continuous (fixedCount F.fixingSubgroup) := fixed_continuous _ op
  have me : Measurable γ := γ.continuous.measurable
  rw [integral_map me.aemeasurable co.aestronglyMeasurable,
    integral_smul_measure,spread_trace,ENNReal.toReal_ofReal hp.log_pos.le,smul_eq_mul]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_mul,Complex.ofReal_natCast]
  have h := data.terms (reciprocal_field F) (Hecke.primitive_of_top _ rfl) Hecke.one_t hp n
  rw [← ramified_euler hp F n, ← h]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => Complex.ofReal_natCast _

theorem spread_invariant (hp : v.p.Prime) (j : ℕ) (a : GalQ) :
    (spreadMeasure hp j).map (fun g => a * g * a⁻¹) = spreadMeasure hp j := by
  have k := ((measurePreserving_mul_left haar a).prod
    (MeasurePreserving.id (inertiaHaar hp))).map_eq
  rw [spreadMeasure,Measure.map_map (by fun_prop) (spread_cont hp j).measurable]
  conv_rhs =>
    rw [← k, Measure.map_map (spread_cont hp j).measurable (by fun_prop)]
  congr 1

end ReturnComparison.Gaussian
