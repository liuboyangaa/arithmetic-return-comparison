import Gaussian.InfinitePoints

/-! Extract each of the two archimedean colours by a single permutation
character that separates conjugation and the identity. -/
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

variable {g : GalQ} {t : Level GalQ}

def ArchPair (γ : Z →ₜ* GalQ) (H : Subgroup Z) (c : GalQ) : Prop :=
  ∀ z ∈ H, γ z = 1 ∨ γ z = c

def archSign (g : GalQ) : ℝ := if g = 1 then 1 else -1

def archShare (g : GalQ) (u : ℝ) : ℝ :=
  (1 + archSign g * Real.exp (-|u|)) / 2

theorem share_range (g : GalQ) (u : ℝ) : archShare g u ∈ Icc (0:ℝ) 1 := by
  have a : Real.exp (-|u|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  have b := Real.exp_pos (-|u|)
  simp only [mem_Icc,archShare,archSign]
  split <;> constructor <;> linarith

theorem trace_share (h : ComplexAt v c) (n : t.q c ≠ 1)
    (r : g = 1 ∨ g = c) {z : Z} (l : γ z = 1 ∨ γ z = c) :
    archTrace c t.q.ker γ z =
      archSign g * fixedCount t.q.ker 1 *
      ((γ ⁻¹' {g}).indicator (fun _ => (1:ℝ)) z - archShare g (Z.pos z)) := by
  have b := h.nontrivial
  rcases r with rfl|rfl <;> rcases l with l|l <;>
    simp [archTrace,archShare,archSign,archWeight,kernel_counter n,l,b,Ne.symm b] <;> ring

theorem infinity_finite (s : Splits κ D μ) (m : IsCompact W) (p : W ⊆ Ioi 0) :
    IsFiniteMeasure ((μ none).restrict (Z.pos ⁻¹' W)) :=
  isFiniteMeasure_restrict.mpr (s.finite none (Z.isCompact_preimage_pos m)
    (fun h => (lt_irrefl (0:ℝ)) (by simpa using (show 0 < Z.pos 1 from p h)))).ne

theorem share_integrable (s : Splits κ D μ) (g : GalQ) (m : IsCompact W) (p : W ⊆ Ioi 0) :
    IntegrableOn (fun z => archShare g (Z.pos z)) (Z.pos ⁻¹' W) (μ none) := by
  have := infinity_finite s m p
  have ct := Z.continuous_pos
  refine Integrable.of_bound (by unfold archShare; fun_prop) 1 (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (share_range _ _).1]
  exact (share_range _ _).2

theorem share_means [Riemann] (s : Splits κ D μ) (data : Setting E κ S γ)
    (h : ComplexAt v c) (a : ArchPair γ (D none) c)
    (r : g = 1 ∨ g = c) (m : IsCompact W) (p : W ⊆ Ioi 0) :
    (∫ z in Z.pos ⁻¹' W, (γ ⁻¹' {g}).indicator (fun _ => (1:ℝ)) z ∂μ none) =
    ∫ z in Z.pos ⁻¹' W, archShare g (Z.pos z) ∂μ none := by
  obtain ⟨t,n⟩ := levels_separate _ _ h.nontrivial
  rw [map_one] at n
  have op : IsOpen (t.q.ker : Set GalQ) := t.fibre 1
  have k := (fixed_positive op (one_mem _)).ne'
  have e : archSign g ≠ 0 := by unfold archSign; split <;> simp
  have := infinity_finite s m p
  have b := infinity_mean s data h _ op m p
  have eq : archTrace c t.q.ker γ =ᵐ[(μ none).restrict (Z.pos ⁻¹' W)]
      fun z => archSign g * fixedCount t.q.ker 1 *
        ((γ ⁻¹' {g}).indicator (fun _ => (1:ℝ)) z - archShare g (Z.pos z)) := by
    filter_upwards [ae_restrict_of_ae (s.mem none)] with z l
    exact trace_share h n r (a z l.1)
  rw [integral_congr_ae eq,integral_const_mul,integral_sub
    ((integrable_const (1:ℝ)).indicator (show MeasurableSet (γ ⁻¹' {g}) from γ.continuous.measurable (measurableSet_singleton g)))
    (share_integrable s g m p),mul_eq_zero] at b
  exact sub_eq_zero.mp (b.resolve_left (mul_ne_zero e k))

def colourTime (γ : Z →ₜ* GalQ) (ν : Measure Z) (g : GalQ) : Measure ℝ :=
  (ν.restrict (γ ⁻¹' {g})).map Z.pos

theorem share_compact [Riemann] (s : Splits κ D μ) (data : Setting E κ S γ)
    (h : ComplexAt v c) (a : ArchPair γ (D none) c)
    (r : g = 1 ∨ g = c) (m : IsCompact W) (p : W ⊆ Ioi 0) :
    colourTime γ (μ none) g W =
      (((μ none).map Z.pos).withDensity (fun u => ENNReal.ofReal (archShare g u))) W := by
  have b : MeasurableSet (γ ⁻¹' {g}) := γ.continuous.measurable (measurableSet_singleton g)
  have := infinity_finite s m p
  have eq := share_means s data h a r m p
  rw [integral_indicator b,setIntegral_const,smul_eq_mul,mul_one] at eq
  rw [colourTime,Measure.map_apply Z.measurable_pos m.measurableSet,
    Measure.restrict_apply (Z.measurable_pos m.measurableSet),inter_comm,
    ← Measure.restrict_apply b, ← ENNReal.ofReal_toReal (measure_ne_top _ _),
    show ((μ none).restrict (Z.pos ⁻¹' W) (γ ⁻¹' {g})).toReal = _ from eq,
    ofReal_integral_eq_lintegral_ofReal (share_integrable s g m p)
      (.of_forall fun z => (share_range _ _).1),
    withDensity_apply _ m.measurableSet,Measure.restrict_map Z.measurable_pos m.measurableSet,
    lintegral_map (by unfold archShare; fun_prop) Z.measurable_pos]

end ReturnComparison.Gaussian
