import Gaussian.OriginalLift
import AutomorphicForms.GeneralLinear.NumberFields.Statements.LanglandsGroup.UniquenessStatement

/-! The two upstream isogeny predicates are in distinct namespaces.
The Lie tests and the explicit small subgroup tests are interchangeable,
including for the universal uniqueness quantifier. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace CentralKernel
open GaussianFoundations
open GeneralLinearForms.MainStatements₂
open GeneralLinearForms.Unique
variable {A B Γ I : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [Group Γ] [TopologicalSpace Γ]
    {F : I → A → Prop} {G : I → B → Prop}
    {γ : A →ₜ* Γ} {δ : B →ₜ* Γ}

theorem original_isogeny :
    LanglandsGroupUniqueness.Isogenous F G γ δ ↔ Isogenous F G γ δ := by
  constructor
  · rintro ⟨u,n,m,e,⟨a,b⟩,s⟩
    refine ⟨u,n,m,e,⟨a,fun H _ _ _ l => b H l.out⟩,fun f t => ?_⟩
    exact s f ⟨t.1,fun H _ _ _ h => @t.2 H _ _ _ ⟨h⟩⟩
  · rintro ⟨u,n,m,e,⟨a,b⟩,s⟩
    refine ⟨u,n,m,e,⟨a,fun H _ _ _ h => @b H _ _ _ ⟨h⟩⟩,fun f t => ?_⟩
    exact s f ⟨t.1,fun H _ _ _ l => t.2 H l.out⟩

end CentralKernel
end ReturnComparison.Gaussian
