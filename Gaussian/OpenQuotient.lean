import Gaussian.ProjectKernel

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

omit [IsTopologicalGroup B] in
theorem by_kernel (q : A →ₜ* B) (a : Surjective q) (p : IsOpenMap q)
    (N : Subgroup A) [N.Normal] (d : N = q.toMonoidHom.ker) :
    ∃ e : A ⧸ N ≃ₜ* B, ∀ x : A, e (QuotientGroup.mk x) = q x := by
  subst N
  let e := QuotientGroup.quotientKerEquivOfSurjective q.toMonoidHom a
  have u : Continuous e :=
    QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr q.continuous
  have v : IsOpenMap e := QuotientGroup.isOpenQuotientMap_mk.isOpenMap_iff.mpr p
  exact ⟨ContinuousMulEquiv.mk' (e.toEquiv.toHomeomorphOfContinuousOpen u v)
    (map_mul e),fun _ => rfl⟩

end Reduction
end ReturnComparison.Gaussian
