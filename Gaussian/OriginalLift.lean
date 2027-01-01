import Gaussian.Adapted

/-! On ONE side it suffices that the closed derived group of the
identity component is separated by almost simple groups. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations Function Subgroup GeneralLinearForms.Unique Filter
namespace CentralKernel
variable {G H Γ I : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Group Γ] [TopologicalSpace Γ]
    {N : Subgroup G} {M : Subgroup H}
    {F : I → G → Prop} {F' : I → H → Prop} {γ : G →ₜ* Γ} {δ : H →ₜ* Γ}

theorem lift [T2Space H] [CompactSpace H] (iso : Isogenous F F' γ δ)
    (s : Separated (Der H)) :
    ∃ e, Preserves F F' γ δ e ∧
      ∀ u, Preserves F F' γ δ u →
        ∃ y ∈ componentMapKernel γ, ∀ x, u x = e (y * x * y⁻¹) := by
  obtain ⟨m,n,n',q,l,r⟩ := iso
  have h := kernel_bot s
  obtain ⟨a,f⟩ := cancel (m.mpr h)
  obtain ⟨b,g⟩ := cancel h
  let e := (a.trans q).trans b.symm
  have w (x) : q (a x) = b (e x) := (b.apply_symm_apply _).symm
  refine ⟨e,(adapted_iff a b f g w).mp l,?_⟩
  intro u v
  let z := (a.symm.trans u).trans b
  have t (x) : z (a x) = b (u x) := by simp [z]
  obtain ⟨y,k,p⟩ := r z ((adapted_iff a b f g t).mpr v)
  refine ⟨y,k,fun x => b.injective ?_⟩
  rw [← t,← w,f,f,p]

end CentralKernel
end ReturnComparison.Gaussian
