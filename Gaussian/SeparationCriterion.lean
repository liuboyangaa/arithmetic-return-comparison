import Gaussian.Radical

/-! The separation condition is equivalent to triviality of the
published central isogeny kernel. In particular all-open projective
lifting suffices to discharge it, on just one of the two groups. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace CentralKernel
open GeneralLinearForms.Unique GeneralLinearForms.Unique.FactorP GaussianFoundations Function Subgroup
open scoped commutatorElement Classical Topology
variable {K H : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [Group H] [TopologicalSpace H] [T2Space H] {m : Subgroup K}

open OpenGroups
variable {G : Cpt}

theorem separated_of_kernel (h : CentralIsogenyKernel G = ⊥) :
    Separated (Der G) := by
  let D := DerivedCompactGroup G
  have p : IsTopologicallyPerfect D := pf centres
  have : ConnectedSpace D := conn centres
  intro x n
  by_contra e
  have r (m : Subgroup D) (j : FactorP.Top m) : x ∈ ClosedCommutatorWith m := by
    have := j.normal
    have : IsClosed (ClosedCommutatorWith m : Set D) := isClosed_topologicalClosure _
    apply (QuotientGroup.eq_one_iff _).mp
    by_contra b
    exact e ⟨D ⧸ ClosedCommutatorWith m,inferInstance,inferInstance,inferInstance,
      inferInstance,proj _,QuotientGroup.mk'_surjective _,simple_factor p j,b⟩
  have c : x ∈ Subgroup.center D := by
    apply radical_central p
    intro m j
    have := j.normal
    exact topologicalClosure_minimal _ (commutator_le_right _ _) j.closed (r m j)
  have u : x.1 ∈ CentralIsogenyKernel G := by
    refine ⟨⟨(FactorP.mem_center centres x).mp c,x.2⟩,mem_iInf.mpr fun m =>
      mem_iInf.mpr fun j => ?_⟩
    exact (mem_Nn j.1.2.1.le x).mp (r _ (top_of_mem j))
  rw [h,mem_bot] at u
  exact n (Subtype.ext u)

theorem separation_iff :
    Separated (Der G) ↔ CentralIsogenyKernel G = ⊥ :=
  ⟨kernel_bot,separated_of_kernel⟩

theorem separated_of_lifts (h : Lifts G) : Separated (Der G) :=
  separated_of_kernel (s_lifts s_char centres G h)

end CentralKernel

end ReturnComparison.Gaussian
