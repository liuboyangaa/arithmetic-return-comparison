import Gaussian.ProjectWeil

noncomputable section
namespace ReturnComparison.Gaussian
namespace Reduction
open GeneralLinearForms.Unique GaussianFoundations Function Set Filter Topology
open LocalLanglandsTheory Parameters Spectrum
open GaussianFoundations.Motives (GalQ)
open WeilDescent WeilDescent.Native
open scoped Classical
variable {D D' : LocalLanglandsTheory.Datum} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
  {A B : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
open GaussianFoundations.Motives 
variable (S : Parameters.Clock D A) (N : Subgroup A) [N.Normal]
  (h : ∀ x ∈ N, S.γ x = 1)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
variable {W : Candidate} (φ : D.Z →ₜ* W.W)
    (k : ∀ x ∈ N, φ (sec S x) = 1)

theorem factor_support (s : LiftSupport D φ i) : LiftSupport (reduce S N h).datum
    (factor S N h φ k) i := by
  filter_upwards [s] with v t a e x j
  obtain ⟨x,rfl⟩ := (reduce S N h).surj x
  have z : D.prime a.p x = a.P := ((reduce S N h).below x a.p).symm.trans j
  obtain ⟨y,m⟩ := t a e x z
  refine ⟨y,?_⟩
  have r : (a.lift ((reduce S N h).π x) j).val =
      (reduce S N h).π (a.lift x z).val := (reduce S N h).local_map _ _ _ _
  rw [r,factor_value]
  exact m

end Reduction
end ReturnComparison.Gaussian
