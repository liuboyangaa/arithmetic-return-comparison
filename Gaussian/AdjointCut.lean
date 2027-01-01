import Gaussian.MaximalCut

/-! Passing to the adjoint quotient to get a maximal normal subgroup
does not lose the centre in the conclusion about commutators. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations Function Subgroup Set
namespace CentralKernel
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] {K : Subgroup G}
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]

open scoped commutatorElement
def adjoint (φ : K →ₜ* H) : K →ₜ* H ⧸ Subgroup.center H :=
  ⟨(QuotientGroup.mk' _).comp φ.toMonoidHom, QuotientGroup.continuous_mk.comp φ.continuous⟩

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [IsTopologicalGroup H] [T2Space H] in
theorem fibre (φ : K →ₜ* H) (x : K) :
    (x : G) ∈ cut (adjoint φ) ↔ φ x ∈ Subgroup.center H :=
  (cut_mem x).trans (QuotientGroup.eq_one_iff _)

omit [IsTopologicalGroup H] in
theorem vanish (c : IsClosed (K : Set G)) (φ : K →ₜ* H) :
    ⁅K,cut (adjoint φ)⁆.topologicalClosure ≤ cut φ := by
  refine topologicalClosure_minimal _ (commutator_le.mpr ?_) (cut_closed c φ)
  intro x m y n
  let a : K := ⟨x,m⟩
  let b : K := ⟨y,map_subtype_le _ n⟩
  apply (cut_mem ⁅a,b⁆).mpr
  rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
  exact Subgroup.mem_center_iff.mp ((fibre φ b).mp n) _

end CentralKernel
end ReturnComparison.Gaussian
