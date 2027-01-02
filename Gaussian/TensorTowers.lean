import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-! Infinite left tensor divisibility, with arbitrary extra factors.
The obstruction does not depend on the rank of the tested object. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace Factor
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
universe u v u' v'
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasZeroMorphisms C]

def DivisibleBy (A : C) : Prop :=
  ∃ P D : ℕ → C, 𝟙 (P 0) ≠ 0 ∧ ∀ j, Nonempty (P j ≅ (A ⊗ D j) ⊗ P (j+1))

variable {B : Type u'} [Category.{v'} B] [MonoidalCategory B] [HasZeroMorphisms B]

theorem transport (F : C ⥤ B) [F.Faithful] [F.PreservesZeroMorphisms]
    (m : ∀ X Y, F.obj (X ⊗ Y) ≅ F.obj X ⊗ F.obj Y)
    {A : C} {Z : B} (i : F.obj A ≅ Z) (h : DivisibleBy A) : DivisibleBy Z := by
  obtain ⟨P,D,p,d⟩ := h
  refine ⟨F.obj ∘ P,F.obj ∘ D,?_,fun j => ?_⟩
  · intro g
    apply p
    apply F.map_injective
    rw [F.map_id,F.map_zero]
    exact g
  · obtain ⟨u⟩ := d j
    exact ⟨F.mapIso u ≪≫ m _ _ ≪≫ ((m A (D j) ≪≫ (i ⊗ᵢ Iso.refl _)) ⊗ᵢ Iso.refl _)⟩

end Factor
end ReturnComparison.Gaussian
