import Gaussian.ProjectClock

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

theorem project_open : IsOpenMap (project S N) :=
  (IsOpenMap.id.prodMap QuotientGroup.isOpenQuotientMap_mk.isOpenMap).comp
    S.f.toHomeomorph.isOpenMap

omit [IsTopologicalGroup A] in
theorem null (x) : project S N x = 1 ↔ ∃ z ∈ N, sec S z = x := by
  constructor
  · intro r
    have b : (S.f x).1 = 1 := congrArg Prod.fst r
    have c : (QuotientGroup.mk (S.f x).2 : A ⧸ N) = 1 := congrArg Prod.snd r
    exact ⟨_,(QuotientGroup.eq_one_iff _).mp c,S.f.injective
      ((sec_val S _).trans (Prod.ext b.symm rfl))⟩
  · rintro ⟨z,d,rfl⟩
    change ((S.f _).1,(QuotientGroup.mk (S.f _).2 : A ⧸ N)) = _
    rw [sec_val]
    exact Prod.ext rfl ((QuotientGroup.eq_one_iff _).mpr d)

end Reduction
end ReturnComparison.Gaussian
