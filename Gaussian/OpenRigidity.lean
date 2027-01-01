import Gaussian.OpenInner
import Gaussian.OpenGroupInputs

/-! Single compact group theorem. The quotient condition is
checked on the derived group rather than on all representations. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace OpenGroups
open GeneralLinearForms.Unique GaussianFoundations Subgroup Function
open scoped Classical Topology

variable {G Γ : Cpt}

variable [TotallyDisconnectedSpace Γ] {γ : G →ₜ* Γ}

theorem class_inner (o : Over γ) (b : Generic Γ)
    (h : Hilbert G) (j : CentralKernel.Separated (Der G))
    (a : G ≃ₜ* G) (q : ∀ g, IsConj g (a g)) (m : ∀ g, a g * g⁻¹ ∈ Der G) :
    ∃ d ∈ Der G, ∀ g, a g = d*g*d⁻¹ := by
  have u : Der G ≤ componentMapKernel γ := by
    obtain ⟨_,_,_,e,_⟩ := centres.2 G
    rw [← component_eq o,← e]
    exact le_sup_right
  have w (g : G) : γ (a g) = γ g := by
    have k := mem_continuousHomKer_iff.mp (u (m g))
    rwa [map_mul,map_inv,mul_inv_eq_one] at k
  obtain ⟨r,y,n,s⟩ := (rigid_theory G Γ γ b o).2 a (fun g => ⟨w g,q g⟩)
  rw [← component_eq o] at r n s
  exact rigid_derived centres flat_theory cocycle_theory h (CentralKernel.kernel_bot j)
    a m r n (fun x => (s x).1)

end OpenGroups

end ReturnComparison.Gaussian
