import Gaussian.CanonicalFiber

/-! Right inverses suffice in a braided category. No compatibility
data are chosen between distinct twists. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace Grading
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
universe u v u' v'
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]

variable {X Y U V : C}
open CategoryTheory.ObjectProperty
omit [Abelian C] in
def cancel (e : X ⊗ Y ≅ 𝟙_ C) : tensorRight X ⋙ tensorRight Y ≅ 𝟭 C :=
  (tensorRightTensor X Y).symm ≪≫ (tensoringRight C).mapIso e ≪≫ rightUnitorNatIso C

variable [BraidedCategory C]

omit [Abelian C] in
def rightEquiv (e : X ⊗ Y ≅ 𝟙_ C) : C ≌ C :=
  CategoryTheory.Equivalence.mk (tensorRight X) (tensorRight Y)
    (cancel e).symm (cancel (β_ Y X ≪≫ e))

omit [Abelian C] in
theorem right_mono (e : X ⊗ Y ≅ 𝟙_ C) (i : U ⟶ V) [Mono i] :
    Mono (i ▷ X) := (rightEquiv e).functor.map_mono i

theorem right_nonzero (e : X ⊗ Y ≅ 𝟙_ C) (i : U ⟶ V) (n : i ≠ 0) :
    i ▷ X ≠ 0 := by
  let F := (rightEquiv e).functor
  intro t
  apply n
  apply F.map_injective
  rw [F.map_zero]
  exact t

omit [Abelian C] [BraidedCategory C] in
theorem unit_twist {B : Type u'} [Category.{v'} B] [MonoidalCategory B]
    (F : B ⥤ C) [F.EssSurj]
    (m : ∀ X Y, Twist (F.obj (X ⊗ Y)) (F.obj X ⊗ F.obj Y)) :
    ∃ I, Nonempty (F.obj (𝟙_ B) ⊗ I ≅ 𝟙_ C) := by
  let Y := F.objPreimage (𝟙_ C)
  let p : F.obj Y ≅ 𝟙_ C := F.objObjPreimageIso _
  obtain ⟨I,_,⟨i⟩,_⟩ := m (𝟙_ B) Y
  exact ⟨I,⟨(((ρ_ _).symm ≪≫ (Iso.refl _ ⊗ᵢ p.symm)) ⊗ᵢ Iso.refl _) ≪≫
    i.symm ≪≫ F.mapIso (λ_ Y) ≪≫ p⟩⟩

end Grading
end ReturnComparison.Gaussian
