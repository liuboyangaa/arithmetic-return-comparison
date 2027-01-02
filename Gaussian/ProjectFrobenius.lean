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

theorem down_frob (p) (y : A ⧸ N) :
    down S.frobenius N p y ↔ (clock S N h).frobenius p y := by
  constructor
  · rintro ⟨x,⟨σ,c,d,m⟩,rfl⟩
    refine ⟨σ,c,d,?_⟩
    have u := (QuotientGroup.mk' N).map_isConj m
    rw [map_mul S.f] at u
    exact u
  · rintro ⟨σ,c,d,m⟩
    let x := (S.f (D.w p σ * D.s p c)).2
    have q : IsConj (QuotientGroup.mk x) y := by
      unfold x
      rw [map_mul]
      exact m
    obtain ⟨u,e⟩ := isConj_iff.mp q
    obtain ⟨v,rfl⟩ := QuotientGroup.mk_surjective u
    exact ⟨v*x*v⁻¹,⟨σ,c,d,isConj_iff.mpr ⟨v,rfl⟩⟩,by
      change QuotientGroup.mk' N (v*x*v⁻¹) = _
      rw [map_mul,map_mul,map_inv]
      exact e⟩

theorem down_eq : down S.frobenius N = (clock S N h).frobenius :=
  funext fun p => funext fun y => propext (down_frob S N h p y)

end Reduction
end ReturnComparison.Gaussian
