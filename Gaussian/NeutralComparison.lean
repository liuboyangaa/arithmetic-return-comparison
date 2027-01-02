import Gaussian.FiniteGrading
import Gaussian.BlockMeasure
import Gaussian.RelativeClosure

noncomputable section
namespace ReturnComparison.Gaussian
namespace Coherent
open GaussianFoundations GaussianFoundations.Converse GaussianFoundations.Lin.Sub
open CategoryTheory CategoryTheory.MonoidalCategory GaussianFoundations.Statement GaussianFoundations.Sheaf
variable {L : Lin} [World L] [Sheaves L]
variable {E F : Obj L} {k : ℕ}

universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [CategoryTheory.Limits.HasZeroMorphisms C]

theorem no_neutral_lift (A : Factor.Closure C) (F : C ⥤ Obj L) [F.Faithful]
    [F.PreservesZeroMorphisms] (m : ∀ X Y, F.obj (X ⊗ Y) ≅ F.obj X ⊗ F.obj Y)
    {X : C} (h : A.neutral X) (n : 𝟙 X ≠ 0) (e : F.obj X ≅ BlockObj L) : False :=
  block_finite L (Factor.transport F m e (Factor.divisible A h n))

theorem no_neutral_cover (A : Factor.Closure C) (F : C ⥤ Obj L) [F.Faithful]
    [F.PreservesZeroMorphisms] (m : ∀ X Y, F.obj (X ⊗ Y) ≅ F.obj X ⊗ F.obj Y)
    (cover : ∀ Z : Obj L, IsConstant Z → rank Z = 1 →
      ∃ X, A.neutral X ∧ 𝟙 X ≠ 0 ∧ Nonempty (F.obj X ≅ Z)) : False := by
  obtain ⟨u,v,_⟩ := block_measure L
  obtain ⟨X,h,n,⟨e⟩⟩ := cover _ u v
  exact no_neutral_lift A F m h n e

end Coherent
end ReturnComparison.Gaussian
