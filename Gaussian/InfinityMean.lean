import Gaussian.ComplexSheets

/-! Transfer the continuous multiplier to the measure of the chosen
infinite place. Null sets for Lebesgue measure may contain all the
finite-prime atoms, which have to be removed explicitly. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory Filter Topology Set
open GaussianFoundations GaussianFoundations.Zeros GaussianFoundations.Zeros.LFun
open GaussianFoundations.Motives.Conductors QuaternionForms.Cone
open Complex
open scoped ENNReal

variable {a b : ℝ → ℂ} {d : ℝ} {Λ Ξ : ℂ → ℂ} {r r' : ℕ}

open GaussianFoundations.Statement GaussianFoundations.Zeros.Zeta
open ArithmeticFunction (vonMangoldt)
open NumberField

variable {Z : Flow} {γ : Z →ₜ* GalQ} {κ : Measure Z}
  {S : Zeros.Spectrum Z} {E : Zeros.Energy Z} {σ : Zeros.URep Z}
  {K : Type} [Field K] [NumberField K] {ψ : Hecke K} {f : GalQ → ℂ}

open InfinitePlace
open scoped Classical ComplexConjugate
variable {ι : Qbar →+* ℂ} {v : AlgebraicPrime} {c : GalQ}

variable {D : Spot → Subgroup Z} {μ : Spot → Measure Z} {W : Set ℝ}

theorem infinity_transfer (s : Splits κ D μ) (full : Full κ)
    {P : ℝ → Prop} (ae : ∀ᵐ ξ ∂volume.restrict (Ioi (0 : ℝ)), P ξ) :
    ∀ᵐ z ∂μ none, 0 < Z.pos z → P (Z.pos z) := by
  let L := range fun n : ℕ => Real.log n
  have top : ∀ᵐ ξ ∂primeMeasure, ξ ∉ L → P ξ := by
    apply ae_add_measure_iff.mpr
    refine ⟨withDensity_absolutelyContinuous _ _ (ae.mono fun _ a _ => a),
      Measure.ae_sum_iff.mpr fun n => Measure.ae_smul_measure ?_ _⟩
    rw [ae_dirac_eq,eventually_pure]
    exact fun ne => (ne ⟨n,rfl⟩).elim
  have t : ∀ᵐ ξ ∂((μ none).map Z.pos).restrict (Ioi 0), ξ ∉ L → P ξ := by
    rw [s.map_pos]
    refine ae_restrict_of_ae_restrict_of_subset (show Spot.own none ⊆ Ioi 0 from
      fun _ m => m.1.1) ?_
    rwa [full]
  have u := ae_of_ae_map (f := Z.pos) Z.measurable_pos.aemeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mp t)
  filter_upwards [u,measure_eq_zero_iff_ae_notMem.mp
    (s.null_countable (countable_range fun n : ℕ => Real.log n))] with z h n p
  exact h p n

def archTrace (c : GalQ) (H : Subgroup GalQ) (γ : Z →ₜ* GalQ) (z : Z) : ℝ :=
  fixedCount H (γ z) - archWeight (Z.pos z) (fixedCount H 1) (fixedCount H c)

theorem infinity_mean [Riemann] (s : Splits κ D μ) (data : Setting E κ S γ)
    (h : ComplexAt v c) (H : Subgroup GalQ) (op : IsOpen (H : Set GalQ))
    (m : IsCompact W) (p : W ⊆ Ioi 0) :
    ∫ z in Z.pos ⁻¹' W, archTrace c H γ z ∂μ none = 0 := by
  obtain ⟨ρ,a,t,e,w⟩ := complex_integrand data h H op
  have u := infinity_transfer s (IsFull.out data.crosses data.gives) w
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,ofReal_zero,
    ← s.mean none t m.measurableSet p (primeMeasure_lt_top m p).ne]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae u,ae_restrict_mem (Z.measurable_pos m.measurableSet)]
    with z k b
  rw [archTrace,ofReal_sub,e,k (p b)]

theorem arch_integrable (s : Splits κ D μ) (c : GalQ) (γ : Z →ₜ* GalQ)
    (H : Subgroup GalQ) (op : IsOpen (H : Set GalQ)) (m : IsCompact W) (p : W ⊆ Ioi 0) :
    IntegrableOn (archTrace c H γ) (Z.pos ⁻¹' W) (μ none) := by
  have ct : Continuous (archTrace c H γ) := by
    have a := (fixed_continuous H op).comp γ.continuous
    have b := Z.continuous_pos
    unfold archTrace archWeight
    exact a.sub (by fun_prop)
  have k := Z.isCompact_preimage_pos m
  have : IsFiniteMeasure ((μ none).restrict (Z.pos ⁻¹' W)) :=
    isFiniteMeasure_restrict.mpr (s.finite none k
      (fun h => (lt_irrefl (0:ℝ)) (by simpa using (show 0 < Z.pos 1 from p h)))).ne
  obtain ⟨C,b⟩ := k.exists_bound_of_continuousOn ct.continuousOn
  exact Integrable.of_bound ct.aestronglyMeasurable C
    ((ae_restrict_mem k.measurableSet).mono b)

theorem positive_window (s : Splits κ D μ) {z : Z} (m : z ∈ D none)
    (p : 0 < Z.pos z) : ∃ W : Set ℝ, IsCompact W ∧ W ⊆ Ioi 0 ∧
      z ∈ ((μ none).restrict (Z.pos ⁻¹' W)).support := by
  obtain ⟨a,pa,la⟩ := exists_between p
  have b : z ≠ 1 := by rintro rfl; simp at p
  refine ⟨Icc a (Z.pos z + 1),isCompact_Icc,fun _ k => pa.trans_le k.1,?_⟩
  rw [Measure.mem_support_iff_forall]
  intro V o
  rw [Measure.restrict_apply' (Z.measurable_pos measurableSet_Icc)]
  exact (Measure.mem_support_iff_forall _).mp (s.support m b) _
    (inter_mem o (Z.continuous_pos.continuousAt (Icc_mem_nhds la (lt_add_one _))))

end ReturnComparison.Gaussian
