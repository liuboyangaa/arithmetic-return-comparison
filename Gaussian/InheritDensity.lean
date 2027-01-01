import Gaussian.DensityMeans

/-! The two individual hypotheses on the uncalibrated compact
group follow from the calibrated one. -/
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

theorem inherit_density (h : Correspondence D baseQ) (l : Correspondence D' baseQ)
    (u : FiniteCharacters A) (v : DensePlaces T) : DensePlaces S := by
  let : MeasurableSpace A := borel A
  let : MeasurableSpace B := borel B
  have : BorelSpace A := ⟨rfl⟩
  have : BorelSpace B := ⟨rfl⟩
  let μ : Measure A := Measure.haarMeasure ⊤
  let ν : Measure B := Measure.haarMeasure ⊤
  have : μ.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  have : ν.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩
  have : IsProbabilityMeasure ν := ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩
  exact density_from_means S T μ ν h l u v

theorem inherit_all (h : Correspondence D baseQ) (l : Correspondence D' baseQ)
    (u : FiniteCharacters B) (v : DensePlaces T) (o : GeneralLinearForms.Unique.Over T.γ) :
    FiniteCharacters A ∧ tables S = tables T ∧ DensePlaces S ∧
      GeneralLinearForms.Unique.Over S.γ := by
  have a := inherit_finiteness S T h l u
  have b := inherit_density S T h l a v
  have t := automatic_tables S T h l a u
  exact ⟨a,t,b,inherit_components S T h l ((alike_iff S T h l).mpr ⟨b,v,t⟩) o⟩

end WeilDescent
end ReturnComparison.Gaussian
