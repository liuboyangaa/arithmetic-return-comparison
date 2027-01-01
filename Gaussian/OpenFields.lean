import Gaussian.OpenRigidity
import Gaussian.Descent

/-! Single theorem for every open field subgroup. Only rational
data on the compact group and its component projection are used. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace OpenGroups
open GeneralLinearForms.Unique GaussianFoundations Subgroup Function
open scoped Classical Topology

variable {G Γ : Cpt}

variable [TotallyDisconnectedSpace Γ] {γ : G →ₜ* Γ}

theorem over_field (o : Over γ) (U : Subgroup Γ) : Over (overMap γ U) := by
  constructor
  · rintro ⟨u,h⟩
    obtain ⟨g,rfl⟩ := o.1 u
    exact ⟨⟨g,h⟩,rfl⟩
  · have k (g : G) : γ g = 1 ↔ g ∈ connectedComponent (1 : G) := by
      change g ∈ componentMapKernel γ ↔ g ∈ G0 G
      rw [component_eq o]
    have t : (componentMapKernel (overMap γ U) : Set (overGroup γ U)) =
        connectedComponent 1 := Set.ext (over_components k U)
    rw [t]
    exact isConnected_connectedComponent

open GaussianFoundations.Motives (GalQ)
theorem field_inner {π : G →ₜ* GalQ} (o : Over π)
    (h : Hilbert G) (j : CentralKernel.Separated (Der G))
    {U : Subgroup GalQ} (b : IsOpen (U : Set GalQ))
    (a : pre π U ≃ₜ* pre π U) (q : ∀ g, IsConj g (a g))
    (m : ∀ g, (a g).val * (g : G)⁻¹ ∈ Der G) :
    ∃ d : pre π U, d.val ∈ Der G ∧ ∀ g, a g = d*g*d⁻¹ := by
  have v : IsOpen (pre π U : Set G) := b.preimage π.continuous
  let K := G.sub _ (isClosed_of_isOpen _ v)
  let B := Cpt.sub { G := GalQ } U (isClosed_of_isOpen _ b)
  obtain ⟨d,r,t⟩ := class_inner (G := K) (Γ := B) (γ := overMap π U)
    (over_field (Γ := { G := GalQ }) o U) (galois_generic U b)
    (open_hilbert h v) (der_separated v j) a q (fun g => (der_mem v _).mpr (m g))
  exact ⟨d,(der_mem v d).mp r,t⟩

end OpenGroups

end ReturnComparison.Gaussian
