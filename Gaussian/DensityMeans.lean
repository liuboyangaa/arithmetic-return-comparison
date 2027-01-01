import Gaussian.ClassBump
import Gaussian.FrequentBound

/-! Transfer of density by the Haar means of finite character sums.
The argument requires no Tauberian theorem on the unknown side. -/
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

include μ ν in
theorem class_vanish (h : Correspondence D baseQ) (l : Correspondence D' baseQ)
    (u : FiniteCharacters A) (v : DensePlaces T)
    (f : A → ℂ) (c : Continuous f) (k : ∀ x y, f (x*y) = f (y*x))
    (w : ∀ᶠ p in cofinite, ∀ x, S.frobenius p x → f x = 0) : (∫ x, f x ∂μ) = 0 := by
  by_contra n
  let r := ‖∫ x, f x ∂μ‖ / 3
  have t : 0 < r := div_pos (norm_pos_iff.mpr n) (by norm_num)
  obtain ⟨a,d,e⟩ := ClassesP.dense (G := A) μ c k t
  obtain ⟨b,g,z,p,q⟩ := span_transfer S T μ ν h l u d
  have m : ‖∫ y, g y ∂ν‖ ≤ r := by
    apply mean_bound
    apply frequent_bound T v z
    filter_upwards [w,p] with i j x y Y
    obtain ⟨a₀,h₀⟩ := frobenius_nonempty S i
    simpa only [j a₀ h₀,zero_sub,norm_neg,x a₀ y h₀ Y] using e a₀
  have y : ‖(∫ x, f x ∂μ) - ∫ x, a x ∂μ‖ ≤ r := by
    rw [← integral_sub (ClassesP.integrable μ c) (ClassesP.integrable μ b)]
    exact mean_bound μ e
  rw [q] at y
  have i : ‖∫ x, f x ∂μ‖ ≤ r + r := by
    simpa only [sub_add_cancel] using (norm_add_le _ _).trans (add_le_add y m)
  unfold r at *
  linarith

include μ ν in
theorem density_from_means (h : Correspondence D baseQ) (l : Correspondence D' baseQ)
    (u : FiniteCharacters A) (v : DensePlaces T) : DensePlaces S := by
  intro O k a
  obtain ⟨f,c,t,w,z⟩ := class_bump μ k a
  by_contra r
  rw [not_frequently] at r
  apply w
  apply class_vanish S T μ ν h l u v f c t
  filter_upwards [r] with p b x d
  apply z
  intro y q
  obtain ⟨σ,s,g,i⟩ := d
  refine b ⟨_,q,σ,s,g,i.trans (isConj_iff.mpr ⟨y⁻¹,?_⟩)⟩
  rw [inv_inv]

end WeilDescent
end ReturnComparison.Gaussian
