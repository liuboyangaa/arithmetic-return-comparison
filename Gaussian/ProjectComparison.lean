import Gaussian.ProjectFrobenius
import Gaussian.ProjectWeilSupport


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
variable (T : Parameters.Clock D' B) (M : Subgroup B) [M.Normal]
  (k : ∀ y ∈ M, T.γ y = 1)
variable {w : A ⧸ N ≃ₜ* B ⧸ M}

theorem proj_gal (a : Adapted S.frobenius T.frobenius S.γ T.γ N M w) :
    ∀ x, (clock S N h).γ x = (clock T M k).γ (w x) := by
  intro x
  obtain ⟨y,e⟩ := QuotientGroup.mk_surjective (w x)
  obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective x
  rw [← e]
  exact a.1 u y e.symm

variable [CompactSpace A]

theorem comparison (a : Adapted S.frobenius T.frobenius S.γ T.γ N M w)
    (b : CompleteTests D) (c : CompleteTests D') :
    TestComparison (reduce S N h).datum (reduce T M k).datum
      ((clock S N h).lift (clock T M k) w) := by
  have z := a.2
  rw [down_eq S N h,down_eq T M k] at z
  exact ⟨(clock S N h).over_gal (clock T M k) (proj_gal S N h T M k a),
    (clock S N h).open_map,(reduce S N h).complete b,
    test_rational _ _ ((reduce S N h).complete b) ((reduce T M k).complete c) z⟩

end Reduction
end ReturnComparison.Gaussian
