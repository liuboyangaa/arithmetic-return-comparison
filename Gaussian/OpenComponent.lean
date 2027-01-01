import Gaussian.OpenHilbert

/-! The residual automorphism when a single conjugator has
already been found on the connected component. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace OpenGroups
open GeneralLinearForms.Unique GaussianFoundations Subgroup Function
open scoped Classical Topology

variable {G Γ : Cpt}

theorem component_eq [TotallyDisconnectedSpace Γ] {γ : G →ₜ* Γ} (h : Over γ) :
    G0 G = componentMapKernel γ := by
  apply le_antisymm
  · intro x m
    have e := γ.continuous.image_connectedComponent_subset 1 ⟨x,m,rfl⟩
    rw [connectedComponent_eq_singleton] at e
    exact (show γ x = γ 1 from e).trans (map_one γ)
  exact fun _ k => h.2.subset_connectedComponent (one_mem _) k

theorem adjust_component (c : St_centre) {a : G ≃ₜ* G} {y : G}
    (n : y ∈ G0 G) (h : ∀ x ∈ G0 G, a x = y*x*y⁻¹) :
    ∃ d ∈ Der G, d ∈ G0 G ∧ ∀ x ∈ G0 G, a x = d*x*d⁻¹ := by
  obtain ⟨z,r,_,s,_⟩ := c.2 G
  rw [← s, sup_comm] at n
  obtain ⟨d,m,t,j,rfl⟩ := mem_sup_of_normal_right.mp n
  have e : Der G ≤ G0 G := s ▸ le_sup_right
  refine ⟨d,m,e m,fun x k => ?_⟩
  rw [h _ k,mul_assoc d,← j.2 x k]
  group

theorem central_difference {a : G →* G} (r : ∀ g, a g * g⁻¹ ∈ Der G)
    (s : ∀ x ∈ G0 G, a x = x) (l : Der G ≤ G0 G) (g : G) :
    a g * g⁻¹ ∈ IdentityComponentCentre₂ G ⊓ Der G := by
  refine ⟨⟨l (r g),?_⟩,r g⟩
  intro x k
  have e := s _ ((inferInstance : (G0 G).Normal).conj_mem' _ k g)
  rw [map_mul,map_mul,map_inv,s x k] at e
  calc
    x * (a g * g⁻¹) = a g * ((a g)⁻¹ * x * a g) * g⁻¹ := by group
    _ = a g * g⁻¹ * x := by rw [e]; group

end OpenGroups

end ReturnComparison.Gaussian
