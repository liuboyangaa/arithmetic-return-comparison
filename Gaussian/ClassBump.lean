import Gaussian.TraceMean

/-! A missing open set gives a class function of nonzero Haar
mean which vanishes on every Frobenius class in a cofinite set. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GeneralLinearForms.Unique GaussianFoundations NumberField Function LocalLanglandsTheory Filter
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open Parameters
open Spectrum (positive of_rep exists_rep)
open MeasureTheory
open ModelCorollaries.Statement (Rep)
open scoped Classical
variable {W : Candidate} {D D' : LocalLanglandsTheory.Datum} {A B : Cpt}
  (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
  {φ : D.Z →ₜ* W.W} {n d : ℕ}
  {G : Type} [Group G] [TopologicalSpace G]

open GeneralLinearForms.Unique (tr IrrOn)
open GeneralLinearForms.Unique.ClassesP (integral_irr)
variable [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] [BorelSpace B]
    (μ : Measure A) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (ν : Measure B) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] in
theorem class_bump {O : Set A} (k : IsOpen O) (h : O.Nonempty) :
    ∃ f : A → ℂ, Continuous f ∧ (∀ x y, f (x*y) = f (y*x)) ∧
      (∫ x, f x ∂μ) ≠ 0 ∧ ∀ x, (∀ y, y⁻¹*x*y ∉ O) → f x = 0 := by
  obtain ⟨w,v⟩ := h
  obtain ⟨b,l,a,d⟩ := exists_continuous_zero_one_of_isClosed k.isClosed_compl
    (isClosed_singleton (x := w)) (Set.disjoint_singleton_right.mpr (not_not.mpr v))
  let F : A → A → ℝ := fun x y => b (y⁻¹ * x * y)
  let g (x : A) := ∫ y, F x y ∂μ
  have c : Continuous g := by
    have p : Continuous F.uncurry := by unfold F uncurry; fun_prop
    simpa [g] using (continuous_parametric_integral_of_continuous (μ := μ) p isCompact_univ)
  have i : 0 < g w := by
    have r : Continuous (F w) := by unfold F; fun_prop
    refine integral_pos_of_integrable_nonneg_nonzero r (r.integrable_of_hasCompactSupport (.of_compactSpace _))
      (fun y => (d _).1) (x := 1) ?_
    have : b w = 1 := a (Set.mem_singleton _)
    simp [F,this]
  have j : 0 < ∫ x, g x ∂μ :=
    integral_pos_of_integrable_nonneg_nonzero c (c.integrable_of_hasCompactSupport (.of_compactSpace _))
      (fun x => integral_nonneg fun _ => (d _).1) i.ne'
  refine ⟨fun x => (g x : ℂ),Complex.continuous_ofReal.comp c,?_,?_,?_⟩
  · intro x y
    apply congrArg Complex.ofReal
    unfold g
    rw [← integral_mul_left_eq_self (F (x*y)) x]
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    unfold F
    group
  · rw [integral_complex_ofReal]
    exact_mod_cast j.ne'
  · intro x r
    have e : F x = 0 := funext fun y => l (r y)
    simp [g,e]

end WeilDescent
end ReturnComparison.Gaussian
