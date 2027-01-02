import Gaussian.CyclicIsogeny

noncomputable section
namespace ReturnComparison.Gaussian
namespace CyclicLift
open GeneralLinearForms.Unique GaussianFoundations Function Subgroup
open GeneralLinearForms.Unique.FullP GeneralLinearForms.Unique.CosetP
open GeneralLinearForms.Unique.CharacterStabilisers
open OpenGroups
open scoped Classical
variable {I : Type} {G H Γ : Cpt}
    {γ : G →ₜ* Γ} {δ : H →ₜ* Γ} {S : G → H → Prop}
    {Φ Q : Subgroup (G × H)} {F : I → G → Prop} {F' : I → H → Prop}


variable {C : Subgroup (G × H)} {σ : Γ}
  {f : componentMapKernel γ ≃ₜ* componentMapKernel δ}

abbrev cyclic (σ : Γ) : Subgroup Γ := (zpowers σ).topologicalClosure

theorem hits (k : IsClosed (C : Set (G × H))) (r : ∃ p ∈ C, γ p.1 = σ)
    {d : Γ} (m : d ∈ cyclic σ) : ∃ p ∈ C, γ p.1 = d := by
  let g : G × H →ₜ* Γ := γ.comp (ContinuousMonoidHom.fst _ _)
  have c : IsClosed (C.map g.toMonoidHom : Set Γ) := g.continuous.isClosedMap _ k
  have l : cyclic σ ≤ C.map g.toMonoidHom := topologicalClosure_minimal _ (zpowers_le.mpr r) c
  exact l m

theorem both (k : IsClosed (C : Set (G × H))) (r : ∃ p ∈ C, γ p.1 = σ)
    (l : ∀ p ∈ C, γ p.1 = δ p.2) (t : ∀ z : componentMapKernel γ, (z.val,(f z).val) ∈ C) :
    (∀ x : pre γ (cyclic σ), ∃ y, (x.val,y) ∈ C) ∧
    (∀ y : pre δ (cyclic σ), ∃ x, (x,y.val) ∈ C) := by
  constructor
  · intro x
    obtain ⟨⟨a,b⟩,p,e⟩ := hits k r (d := γ x.val) x.property
    have j : γ (a⁻¹ * x.val) = 1 := by
      rw [map_mul,map_inv,show γ a = γ x.val from e,inv_mul_cancel]
    let z : componentMapKernel γ := ⟨_,j⟩
    refine ⟨b*(f z).val,?_⟩
    simpa [z] using C.mul_mem p (t z)
  · intro y
    obtain ⟨⟨a,b⟩,p,e⟩ := hits k r (d := δ y.val) y.property
    have j : δ (b⁻¹ * y.val) = 1 := by
      rw [map_mul,map_inv,show δ b = δ y.val from (l _ p).symm.trans e,inv_mul_cancel]
    let z : componentMapKernel δ := ⟨_,j⟩
    refine ⟨a*(f.symm z).val,?_⟩
    simpa [z] using C.mul_mem p (t (f.symm z))

end CyclicLift
end ReturnComparison.Gaussian
