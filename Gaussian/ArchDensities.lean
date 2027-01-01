import Gaussian.Shares

/-! Positive-time colour densities on the entire half-line, including
the singular end. No finiteness at zero is used. -/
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

variable {g : GalQ}

theorem positive_restrict {ν ρ : Measure ℝ}
    (k : ∀ W : Set ℝ, IsCompact W → W ⊆ Ioi 0 → ν W < ⊤ ∧ ν W = ρ W) :
    ν.restrict (Ioi 0) = ρ.restrict (Ioi 0) := by
  let B (n : ℕ × ℕ) := Icc (1 / (n.1 + 1:ℝ)) (n.2:ℝ)
  have p (n : ℕ × ℕ) : B n ⊆ Ioi (0:ℝ) :=
    fun _ h => lt_of_lt_of_le (by positivity : (0:ℝ) < 1 / (n.1 + 1:ℝ)) h.1
  have e : Ioi (0:ℝ) = ⋃ n, B n := by
    refine Subset.antisymm (fun x h => ?_) (iUnion_subset p)
    obtain ⟨n,a⟩ := exists_nat_one_div_lt (show 0 < x from h)
    obtain ⟨m,b⟩ := exists_nat_ge x
    exact mem_iUnion.mpr ⟨(n,m),a.le,b⟩
  rw [e,Measure.restrict_iUnion_congr]
  intro i
  have c : IsCompact (B i) := isCompact_Icc
  have : IsFiniteMeasure (ν.restrict (B i)) := isFiniteMeasure_restrict.mpr (k _ c (p i)).1.ne
  apply Measure.ext_of_Icc
  intro x y _
  rw [Measure.restrict_apply measurableSet_Icc, Measure.restrict_apply measurableSet_Icc]
  exact (k _ (isCompact_Icc.inter c) (inter_subset_right.trans (p i))).2

theorem labelled_positive [Riemann] (s : Splits κ D μ) (data : Setting E κ S γ)
    (h : ComplexAt v c) (a : ArchPair γ (D none) c) (r : g = 1 ∨ g = c) :
    (colourTime γ (μ none) g).restrict (Ioi 0) =
    (((μ none).map Z.pos).restrict (Ioi 0)).withDensity
      (fun u => ENNReal.ofReal (archShare g u)) := by
  rw [← restrict_withDensity measurableSet_Ioi]
  apply positive_restrict
  intro W m p
  refine ⟨?_,share_compact s data h a r m p⟩
  rw [colourTime, Measure.map_apply Z.measurable_pos m.measurableSet]
  exact lt_of_le_of_lt (Measure.restrict_le_self _)
    (s.finite none (Z.isCompact_preimage_pos m)
    (fun k => (lt_irrefl (0:ℝ)) (by simpa using (show 0 < Z.pos 1 from p k))))

def archDensity (g : GalQ) (u : ℝ) : ℝ :=
  (2 * |1 - archSign g * Real.exp (-u)|)⁻¹

theorem arch_factor (g : GalQ) {u : ℝ} (p : 0 < u) :
    Spot.density none u * archShare g u = archDensity g u := by
  have ne := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr p)
  have po := Real.exp_pos (-u)
  have e : Real.exp (-u / 2) ^ 4 = Real.exp (-u) ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    ring
  change (1 - Real.exp (-u / 2) ^ 4)⁻¹ * _ = _
  have A : 0 < 1 - Real.exp (-u) := sub_pos.mpr ne
  have B : 0 < 1 + Real.exp (-u) := by positivity
  rw [e]
  have E : 1 - Real.exp (-u) ^ 2 = (1 - Real.exp (-u)) * (1 + Real.exp (-u)) := by ring
  rw [E,archShare,archDensity,abs_of_pos p]
  unfold archSign
  split
  · rw [one_mul,abs_of_pos A]
    field_simp
  · rw [neg_one_mul,sub_neg_eq_add,abs_of_pos B,← sub_eq_add_neg]
    field_simp

theorem positive_colours [Riemann] (s : Splits κ D μ) (data : Setting E κ S γ)
    (h : ComplexAt v c) (a : ArchPair γ (D none) c) (r : g = 1 ∨ g = c) :
    (colourTime γ (μ none) g).restrict (Ioi 0) =
    (volume.restrict (Ioi 0)).withDensity (fun u => ENNReal.ofReal (archDensity g u)) := by
  have full := IsFull.out data.crosses data.gives
  rw [labelled_positive s data h a r, s.map_pos,
    ← Measure.restrict_restrict_of_subset (show Spot.own none ⊆ Ioi 0 from fun _ m => m.1.1),
    show (κ.map Z.pos).restrict (Ioi 0) = _ from full, Spot.primeMeasure_restrict_own]
  simp only [Spot.vol,Spot.measure,Option.elim,ENNReal.ofReal_one,one_smul]
  rw [← withDensity_mul _ (by unfold Spot.density; simp only [Option.elim]; fun_prop)
    (by unfold archShare; fun_prop)]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with u p
  exact (ENNReal.ofReal_mul (zero_le_one.trans (Spot.one_le_density none p))).symm.trans
    (congrArg ENNReal.ofReal (arch_factor g p))

end ReturnComparison.Gaussian
