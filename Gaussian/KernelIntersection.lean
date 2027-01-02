import Gaussian.NativeFlat

/-! Compute the exact kernel as an intersection, for every element.
This allows us to discard the choice of compact splitting in the quotient. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace CentralKernel
open GeneralLinearForms.Unique GeneralLinearForms.Unique.FactorP GaussianFoundations Function Subgroup
open scoped commutatorElement Classical Topology
variable {K H : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [Group H] [TopologicalSpace H] [T2Space H] {m : Subgroup K}

open OpenGroups
variable {G : Cpt}


def invisible (D : Type) [Group D] [TopologicalSpace D] : Subgroup D where
  carrier := {x | ∀ (T : Type) [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [T2Space T]
    (φ : D →ₜ* T), Surjective φ → Lie.IsSimple (T ⧸ Subgroup.center T) → φ x = 1}
  one_mem' := fun _ _ _ _ _ _ _ _ => map_one _
  mul_mem' := by
    intro x y h j T _ _ _ _ φ l t
    rw [map_mul,h T φ l t,j T φ l t,mul_one]
  inv_mem' := by
    intro x h T _ _ _ _ φ l t
    rw [map_inv,h T φ l t,inv_one]

theorem iff_invisible (x : Der G) : x ∈ invisible (Der G) ↔ x.val ∈ CentralIsogenyKernel G := by
  refine ⟨?_,fun a _ _ _ _ _ f u l => (cut_mem x).mp (test f u l a)⟩
  let D := DerivedCompactGroup G
  have p : IsTopologicallyPerfect D := pf centres
  have : ConnectedSpace D := conn centres
  intro e
  have r (m : Subgroup D) (j : FactorP.Top m) : x ∈ ClosedCommutatorWith m := by
    have := j.normal
    have : IsClosed (ClosedCommutatorWith m : Set D) := isClosed_topologicalClosure _
    apply (QuotientGroup.eq_one_iff _).mp
    by_contra b
    exact b (e _ (proj _) (QuotientGroup.mk'_surjective _) (simple_factor p j))
  have c : x ∈ Subgroup.center D := by
    apply radical_central p
    intro m j
    have := j.normal
    exact topologicalClosure_minimal _ (commutator_le_right _ _) j.closed (r m j)
  show x.1 ∈ CentralIsogenyKernel G
  refine ⟨⟨(FactorP.mem_center centres x).mp c,x.2⟩,mem_iInf.mpr fun m =>
    mem_iInf.mpr fun j => ?_⟩
  exact (mem_Nn j.1.2.1.le x).mp (r _ (top_of_mem j))

omit [IsTopologicalGroup K] [T2Space H] in
theorem carry (e : K ≃ₜ* H) {x : K} (p : x ∈ invisible K) : e x ∈ invisible H := by
  intro T _ _ _ _ f u l
  exact p T (f.comp ⟨e.toMonoidHom,e.continuous⟩) (u.comp e.surjective) l

end CentralKernel
end ReturnComparison.Gaussian
