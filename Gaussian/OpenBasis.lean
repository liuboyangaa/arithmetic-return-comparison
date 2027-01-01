import Gaussian.OpenIntersection

/-! Replace all open subgroups by preimages of open normal
subgroups of the totally disconnected quotient. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace OpenGroups
open GeneralLinearForms.Unique GaussianFoundations Subgroup Function
open scoped Classical Topology

variable {G Γ : Cpt}

variable [TotallyDisconnectedSpace Γ] {γ : G →ₜ* Γ}

theorem smaller_base (h : Over γ) {V : Subgroup G} (o : IsOpen (V : Set G)) :
    ∃ U : Subgroup Γ, IsOpenNormal U ∧ pre γ U ≤ V := by
  have open_img : IsOpen (γ '' (V : Set G)) :=
    γ.toMonoidHom.isOpenMap_of_sigmaCompact h.1 γ.continuous _ o
  obtain ⟨U,b,i⟩ := GenericP.exists_on (Γ := Γ) (open_img.mem_nhds
    (show (1 : Γ) ∈ γ '' (V : Set G) from ⟨1,V.one_mem,map_one _⟩))
  have k : componentMapKernel γ ≤ V := by
    rw [← component_eq h]
    exact (show IsClopen (V : Set G) from
      ⟨V.isClosed_of_isOpen o,o⟩).connectedComponent_subset V.one_mem
  refine ⟨U,b,fun x m => ?_⟩
  obtain ⟨y,r,t⟩ := i (show γ x ∈ U from m)
  have l : x*y⁻¹ ∈ componentMapKernel γ := by
    rw [mem_continuousHomKer_iff,map_mul,map_inv,t,mul_inv_cancel]
  exact (V.mul_mem_cancel_right (inv_mem r)).mp (k l)

theorem derived_iff (c : St_centre) (h : Over γ) {x : G} (k : γ x = 1) :
    x ∈ Der G ↔ ∀ U : Subgroup Γ, IsOpenNormal U →
      x ∈ (⁅pre γ U,pre γ U⁆ : Subgroup G).topologicalClosure := by
  constructor
  · intro m U _
    have y : G0 G ≤ pre γ U := by
      rw [component_eq h]
      exact fun a j => show γ a ∈ U by rw [mem_continuousHomKer_iff.mp j]; exact U.one_mem
    exact topologicalClosure_mono (commutator_mono y y) m
  · intro m
    refine open_intersection c (by rw [component_eq h];exact k) ?_
    intro V o
    obtain ⟨U,b,i⟩ := smaller_base h o
    exact topologicalClosure_mono (commutator_mono i i) (m U b)

end OpenGroups

end ReturnComparison.Gaussian
