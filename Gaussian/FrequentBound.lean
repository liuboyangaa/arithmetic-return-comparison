import Gaussian.TraceMean

/-! A uniform estimate on all but finitely many Frobenius classes
implies a uniform bound on the continuous partner when its visits
are dense. This needs neither a uniform Lie test nor equidistribution. -/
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


theorem frequent_bound (v : DensePlaces T) {g : B → ℂ} (c : Continuous g)
    {r : ℝ} (k : ∀ᶠ p in cofinite, ∀ y, T.frobenius p y → ‖g y‖ ≤ r) :
    ∀ y, ‖g y‖ ≤ r := by
  intro y
  by_contra! e
  let O := {y | r < ‖g y‖}
  obtain ⟨p,⟨t,b,a⟩,l⟩ := ((v O (isOpen_lt continuous_const c.norm) ⟨y,e⟩).and_eventually k).exists
  exact not_lt.mpr (l t a) b

theorem mean_bound {G : Type} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    {g : G → ℂ} {r : ℝ} (k : ∀ y, ‖g y‖ ≤ r) :
    ‖∫ y, g y ∂μ‖ ≤ r := by
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall k)

end WeilDescent
end ReturnComparison.Gaussian
