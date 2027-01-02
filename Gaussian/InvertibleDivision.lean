import Gaussian.CopyCapacity
import Gaussian.InvertibleAction

noncomputable section
namespace ReturnComparison.Gaussian
namespace Rigid
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CategoryTheory.Preadditive Arithmetic
universe u v u' v'
variable {C : Type u} [Category.{v} C] [Abelian C] {U V X Y Z : C}
variable [MonoidalCategory C]
open Grading

def UnitObj (X : C) : Prop := ∃ Y : C, Nonempty (X ⊗ Y ≅ 𝟙_ C)

omit [Abelian C] in
theorem base : UnitObj (𝟙_ C) := ⟨_,⟨λ_ _⟩⟩

omit [Abelian C] in
theorem UnitObj.mul (a : UnitObj U) (b : UnitObj V) : UnitObj (U ⊗ V) := by
  obtain ⟨A,⟨i⟩⟩ := a
  obtain ⟨B,⟨j⟩⟩ := b
  exact ⟨B ⊗ A,⟨(α_ U V _ ) ≪≫ (Iso.refl _ ⊗ᵢ
    ((α_ V B A).symm ≪≫ (j ⊗ᵢ Iso.refl _) ≪≫ λ_ _)) ≪≫ i⟩⟩

omit [Abelian C] in
theorem UnitObj.congr (a : UnitObj U) (e : X ≅ U) : UnitObj X := by
  obtain ⟨A,⟨i⟩⟩ := a
  exact ⟨_,⟨(e ⊗ᵢ Iso.refl _) ≪≫ i⟩⟩

omit [MonoidalCategory C] in
theorem Division.congr (a : Division U) (e : X ≅ U) : Division X := by
  constructor
  · intro h
    exact a.1 ((IsZero.iff_id_eq_zero U).mp (((IsZero.iff_id_eq_zero X).mpr h).of_iso e.symm))
  · intro f h
    have g : f = e.hom ≫ (e.inv ≫ f ≫ e.hom) ≫ e.inv := by simp
    have r : e.inv ≫ f ≫ e.hom ≠ 0 := by
      intro k
      exact h (g.trans (by simp [k]))
    have := a.2 _ r
    rw [g]
    infer_instance

omit [MonoidalCategory C] in
theorem Division.transport (a : Division U) (F : C ≌ C) : Division (F.functor.obj U) := by
  refine ⟨fun h => a.1 (F.functor.map_injective (by simpa using h)),?_⟩
  intro f h
  have r : F.functor.preimage f ≠ 0 := by
    intro k
    exact h ((F.functor.map_preimage f).symm.trans (by rw [k,F.functor.map_zero]))
  have := a.2 _ r
  rw [← F.functor.map_preimage f]
  infer_instance

variable [BraidedCategory C]

theorem UnitObj.division (a : UnitObj U) (b : Division (𝟙_ C)) : Division U := by
  obtain ⟨Y,⟨i⟩⟩ := a
  exact (b.transport (rightEquiv i)).congr (λ_ _).symm

end Rigid
end ReturnComparison.Gaussian
