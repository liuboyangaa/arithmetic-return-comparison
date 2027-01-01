import Gaussian.CentralTest

/-! Arbitrary products and closed subdirect products work, even
with nontrivial centre on every factor. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations Function Subgroup GeneralLinearForms.Unique
namespace CentralKernel
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] {K : Subgroup G}
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
variable {J : Type} [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [T2Space J]

variable {I : Type} {T : I → Type}
    [∀ i, Group (T i)] [∀ i, TopologicalSpace (T i)]
    [∀ i, IsTopologicalGroup (T i)] [∀ i, T2Space (T i)]

omit [IsTopologicalGroup H] [T2Space H] in
theorem subdirect (p : ∀ i, H →ₜ* T i) (u : ∀ i, Surjective (p i))
    (s : ∀ i, Lie.IsSimple (T i ⧸ Subgroup.center (T i)))
    (j : Injective (fun x => fun i => p i x)) : Separated H := by
  intro x h
  obtain ⟨i,k⟩ : ∃ i, p i x ≠ 1 := by
    by_contra! r
    exact h (j (funext fun i => (r i).trans (map_one _).symm))
  exact ⟨T i,inferInstance,inferInstance,inferInstance,inferInstance,p i,u i,s i,k⟩

omit [IsTopologicalGroup H] [T2Space H] in
theorem product (e : H ≃ₜ* (∀ i, T i))
    (s : ∀ i, Lie.IsSimple (T i ⧸ Subgroup.center (T i))) : Separated H := by
  classical
  let p : ∀ i, H →ₜ* T i := fun i =>
    ⟨(Pi.evalMonoidHom T i).comp e.toMonoidHom, (continuous_apply i).comp e.continuous⟩
  have u (i) : Surjective (p i) := by
    intro y
    obtain ⟨x,w⟩ := e.surjective (Function.update 1 i y)
    exact ⟨x,by change e x i = y; simp [w]⟩
  exact subdirect p u s e.injective

end CentralKernel
end ReturnComparison.Gaussian
