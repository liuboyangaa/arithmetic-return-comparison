import Gaussian.CoherentSeparation
import GaussianModel.Foundations.Sheaves.Main

/-! Specialization to the actual choice of sheaves from World,
with no sheaf-building, marking, or code hypothesis. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace Profile
open GaussianFoundations GaussianFoundations.Converse CategoryTheory CategoryTheory.MonoidalCategory
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
  {A : Factor.Closure C}

theorem separation (L : Lin) [World L] (V : Factor.Place A) (d : Factor.HasDoubles A) :
    ¬ ∃ e : C ≌ Obj L, ∀ X Y, Nonempty (e.functor.obj (X ⊗ Y) ≅
      e.functor.obj X ⊗ e.functor.obj Y) := by
  rintro ⟨e,m⟩
  exact no_equivalence V d e m

theorem separation_reverse (L : Lin) [World L] (V : Factor.Place A) (d : Factor.HasDoubles A) :
    ¬ ∃ e : Obj L ≌ C, ∀ X Y, Nonempty (e.functor.obj (X ⊗ Y) ≅
      e.functor.obj X ⊗ e.functor.obj Y) := by
  rintro ⟨e,m⟩
  exact no_reverse V d e m

end Profile
end ReturnComparison.Gaussian
