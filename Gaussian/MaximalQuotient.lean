import Gaussian.SeparatedQuotient
noncomputable section
namespace ReturnComparison.Gaussian
namespace Reduction
open GaussianFoundations Function Set
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open CentralKernel (Separated)
open scoped Classical
variable {W : Candidate}
  {G H T : Type} [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H] [Group T] [TopologicalSpace T]
  {φ : G →ₜ* W.W} {ψ : H →ₜ* W.W}

variable [IsTopologicalGroup G]
variable (φ : G →ₜ* W.W) [(defect φ).Normal]

def projectDefect : G →ₜ* G ⧸ defect φ :=
  ⟨QuotientGroup.mk' _,QuotientGroup.continuous_mk⟩

omit [IsTopologicalGroup G] in
theorem projects : Surjective (projectDefect φ) := QuotientGroup.mk'_surjective _

theorem projects_open : IsOpenMap (projectDefect φ) := QuotientGroup.isOpenMap_coe

omit [IsTopologicalGroup G] in
theorem projects_kernel : (projectDefect φ).toMonoidHom.ker = defect φ := by
  ext x
  exact QuotientGroup.eq_one_iff _

def toWeil : G ⧸ defect φ →ₜ* W.W :=
  lower (defect φ) φ (fun _ h => (Subgroup.map_subtype_le _ h : _ ∈ φ.toMonoidHom.ker))

theorem embodies : Separated (toWeil φ).toMonoidHom.ker :=
  separated (projectDefect φ) (projects φ) (projects_open φ) (φ := φ) (ψ := toWeil φ)
    (fun _ => rfl) (projects_kernel φ)

theorem universal (q : G →ₜ* H) (s : Surjective q) (l : ∀ x, ψ (q x) = φ x)
    (a : Separated ψ.toMonoidHom.ker) :
    ∃! g : (G ⧸ defect φ) →ₜ* H, (∀ x, g (projectDefect φ x) = q x) ∧
      Surjective g ∧ (∀ z, ψ (g z) = toWeil φ z) := by
  obtain ⟨g,k,u⟩ := via (projectDefect φ) (projects_open φ) (projects φ) q
    (fun _ h => minimal q s l a ((projects_kernel φ).le h))
  refine ⟨g,⟨k,?_,?_⟩,fun g' t => u g' t.1⟩
  · intro y
    obtain ⟨x,rfl⟩ := s y
    exact ⟨_,k x⟩
  · intro z
    obtain ⟨x,rfl⟩ := projects φ z
    rw [k,l]
    rfl

end Reduction
end ReturnComparison.Gaussian
