import Gaussian.CentralCut

noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations Function Subgroup Set
namespace CentralKernel
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] {K : Subgroup G}
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
variable {φ : K →ₜ* H}

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem maximal_cut (c : IsClosed (K : Set G)) (s : Lie.IsSimple H) (u : Surjective φ) :
    Maximal (fun N : Subgroup G => IsClosed (N : Set G) ∧ N < K ∧ ⁅K,N⁆ ≤ N) (cut φ) := by
  have l := cut_lt s u
  refine ⟨⟨cut_closed c φ,l,?_⟩,?_⟩
  · have u : (cut φ).subgroupOf K = φ.toMonoidHom.ker := SetLike.ext fun x => cut_mem x
    rw [← le_normalizer_iff_commutator_le_right,← normal_subgroupOf_iff_le_normalizer l.le,
      u]
    infer_instance
  rintro M ⟨o,t,r⟩ m
  let : CompactSpace K := isCompact_iff_compactSpace.mp c.isCompact
  have n : (M.subgroupOf K).Normal := (normal_subgroupOf_iff_le_normalizer t.le).mpr
    (le_normalizer_iff_commutator_le_right.mpr r)
  have a : φ.toMonoidHom.ker ≤ M.subgroupOf K := fun x h => m ((cut_mem x).mpr h)
  have b := n.map φ.toMonoidHom u
  have d : IsClosed (M.subgroupOf K : Set K) := o.preimage continuous_subtype_val
  have z := s.normal _ b (d.isCompact.image φ.continuous).isClosed
  have e := comap_map_eq_self a
  rcases z with z|z
  · rw [z] at e
    intro x k
    exact (cut_mem ⟨x,t.le k⟩).mpr (show (⟨x,t.le k⟩ : K) ∈
      (⊥ : Subgroup H).comap φ.toMonoidHom from e.symm ▸ (show (⟨x,t.le k⟩ : K) ∈ M.subgroupOf K from k))
  · rw [z,comap_top] at e
    exact (t.not_ge (fun x k => show (⟨x,k⟩ : K) ∈ M.subgroupOf K from
      (show (⊤ : Subgroup K) ≤ M.subgroupOf K from e.le) trivial)).elim

end CentralKernel
end ReturnComparison.Gaussian
