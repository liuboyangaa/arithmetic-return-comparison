import Gaussian.Negative

/-! The archimedean formula holds for every completion, with no
time-zero atom. -/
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

variable {g c : GalQ}

def archTime (g : GalQ) : Measure ℝ :=
  volume.withDensity fun u => ENNReal.ofReal (archDensity g u)

theorem archDensity_reverse (g : GalQ) (u : ℝ) :
    archDensity g (-u) = archDensity g u * Real.exp (-u) := by
  have e : |1 - archSign g * Real.exp (- -u)| =
      |1 - archSign g * Real.exp (-u)| * Real.exp u := by
    rw [neg_neg]
    nth_rw 2 [← abs_of_pos (Real.exp_pos u)]
    rw [← abs_mul,sub_mul, mul_assoc, ← Real.exp_add,neg_add_cancel,Real.exp_zero,
      mul_one,one_mul]
    unfold archSign
    split
    · rw [one_mul,abs_sub_comm]
    · rw [neg_one_mul,sub_neg_eq_add,sub_neg_eq_add,add_comm]
  rw [archDensity,archDensity,e,← mul_assoc,mul_inv,Real.exp_neg u]

theorem archTime_reverse (g : GalQ) : Reflects (archTime g) := by
  let d := fun u => ENNReal.ofReal (archDensity g u)
  have n : Measurable d := by unfold d archDensity; fun_prop
  have w : Measurable reverseWeight := by unfold reverseWeight; fun_prop
  have a := push_density (volume : Measure ℝ) measurable_neg (n.comp measurable_neg)
  rw [Measure.map_neg_eq_self,show (d ∘ Neg.neg) ∘ Neg.neg = d by ext; simp] at a
  have b : d ∘ Neg.neg = d * reverseWeight := by
    ext u
    exact (congrArg ENNReal.ofReal (archDensity_reverse g u)).trans
      (ENNReal.ofReal_mul' (Real.exp_pos _).le)
  unfold Reflects archTime
  rw [← a,b,withDensity_mul _ n w,restrict_withDensity measurableSet_Ioi]

theorem colour_eq [Zeros.Riemann] (s : Splits κ D μ) (data : Setting E κ S γ)
    (h : ComplexAt v c) (a : ArchPair γ (D none) c)
    (b : Reverses (μ none)) (r : g = 1 ∨ g = c) :
    colourTime γ (μ none) g = archTime g := by
  have i : g⁻¹ = g := by
    rcases r with rfl|rfl
    · exact inv_one
    · exact inv_eq_of_mul_eq_one_right h.square
  refine reflects_ext (colour_reverse b γ i) (archTime_reverse g) ?_ ?_ ?_
  · rw [colourTime,Measure.map_apply Z.measurable_pos (measurableSet_singleton _)]
    exact measure_mono_null (Subset.refl _) ((Measure.restrict_le_self _).trans_eq
      (s.null 0) |>.antisymm bot_le)
  · exact withDensity_absolutelyContinuous _ _ (measure_singleton _)
  · rw [archTime,restrict_withDensity measurableSet_Ioi]
    exact positive_colours s data h a r

theorem completion_colours (A : Cone.Arithmetic α κ) (data : Setting E κ S γ)
    (h : o.IsOver none) (C : o.Completion) (m : ArchCarries γ o.D v) :
    ∃ c, ComplexAt v c ∧ (∀ᵐ z ∂C.measure none, γ z = 1 ∨ γ z = c) ∧
      ∀ g : GalQ, g = 1 ∨ g = c → colourTime γ (C.measure none) g = archTime g := by
  have := Zeros.riemann Main.riemann
  obtain ⟨D,μ,s,e,j⟩ := A.exists_splits h C
  obtain ⟨c,k,l⟩ := m
  have a : ArchPair γ (D none) c := fun z u =>
    (l _ _).mp ⟨z,e ▸ u,rfl,rfl⟩
  refine ⟨c,k,?_,fun g r => ?_⟩
  · rw [← j]
    exact (s.mem none).mono fun z n => a z n.1
  · rw [← j]
    exact colour_eq s data k a (j.symm ▸ completion_reverses A C none) r

end ReturnComparison.Gaussian
