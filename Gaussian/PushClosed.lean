import Gaussian.OpenBasis

/-! Monotonicity after topological closure for continuous
homomorphisms, including non-surjective ones. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace OpenGroups
open GeneralLinearForms.Unique GaussianFoundations Subgroup Function
open scoped Classical Topology

open scoped commutatorElement
variable {A B : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    {U : Subgroup A} {V : Subgroup B} {x : A}

theorem push_closed (f : A →ₜ* B) (k : ∀ a ∈ U, f a ∈ V)
    (n : x ∈ (⁅U,U⁆ : Subgroup A).topologicalClosure) :
    f x ∈ (⁅V,V⁆ : Subgroup B).topologicalClosure := by
  have r : (⁅U,U⁆ : Subgroup A).topologicalClosure ≤
      (⁅V,V⁆ : Subgroup B).topologicalClosure.comap f.toMonoidHom := by
    apply topologicalClosure_minimal _ _ ((isClosed_topologicalClosure _).preimage f.continuous)
    apply commutator_le.mpr
    intro a h b l
    change f ⁅a,b⁆ ∈ (⁅V,V⁆ : Subgroup B).topologicalClosure
    rw [map_commutatorElement]
    exact le_topologicalClosure _ (commutator_mem_commutator (k a h) (k b l))
  exact r n

end OpenGroups

end ReturnComparison.Gaussian
