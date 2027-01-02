import Gaussian.CalibrateUnits

noncomputable section
namespace ReturnComparison.Gaussian
namespace Rigid
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CategoryTheory.Preadditive Arithmetic
universe u v u' v'
variable {C : Type u} [Category.{v} C] [Abelian C] {U V X Y Z : C}
variable [MonoidalCategory C]
open Grading
variable {D : Type u'} [Category.{v'} D] [Abelian D] [MonoidalCategory D]
  (F : D ⥤ C) [F.PreservesZeroMorphisms] [PreservesBinaryBiproducts F]
  (a : Sums D) (m : ∀ X Y, Twist (F.obj (X ⊗ Y)) (F.obj X ⊗ F.obj Y))
variable [BraidedCategory C]

variable (s : Scale C) [F.EssSurj]

omit [Abelian C] in
theorem remove_unit (h : UnitObj U) (p : U ⊗ X ≅ U ⊗ Y) : Nonempty (X ≅ Y) := by
  obtain ⟨Z,⟨i⟩⟩ := h
  let G := (rightEquiv i).functor
  exact ⟨G.preimageIso ((β_ X U) ≪≫ p ≪≫ β_ U Y)⟩

include a m s in
theorem translate (v : UnitObj V) :
    ∃ y, (∀ x, Nonempty (F.obj (x ⊗ y) ≅ F.obj x ⊗ V)) ∧
      Nonempty (F.obj y ≅ F.obj (𝟙_ D) ⊗ V) := by
  let H := F.obj (𝟙_ D)
  let y := F.objPreimage (H ⊗ V)
  let j : F.obj y ≅ H ⊗ V := F.objObjPreimageIso _
  have k : UnitObj H := unit_twist F m
  refine ⟨y,fun x => remove_unit k ?_,⟨j⟩⟩
  let X := F.obj x
  exact (normalize F a m s x y ((k.mul v).congr j)).some ≪≫
    (Iso.refl _ ⊗ᵢ j) ≪≫ (α_ X H V).symm ≪≫
      ((β_ X H) ⊗ᵢ Iso.refl _) ≪≫ α_ H X V

variable [F.Full] [F.Faithful]

include a m s in
theorem lift_unit (v : UnitObj V) :
    ∃ y, UnitObj y ∧ ∀ x, Nonempty (F.obj (x ⊗ y) ≅ F.obj x ⊗ V) := by
  obtain ⟨y,t,⟨i⟩⟩ := translate F a m s v
  obtain ⟨J,⟨e⟩⟩ := v
  obtain ⟨z,r,_⟩ := translate F a m s (show UnitObj J from ⟨_,⟨β_ J V ≪≫ e⟩⟩)
  refine ⟨y,⟨z,⟨F.preimageIso ?_⟩⟩,t⟩
  exact (r y).some ≪≫ (i ⊗ᵢ Iso.refl _) ≪≫ α_ _ V J ≪≫
    (Iso.refl _ ⊗ᵢ e) ≪≫ ρ_ _

include a m s in
theorem reflect {x y : D} (b : Twist (F.obj x) (F.obj y)) : Twist x y := by
  obtain ⟨I,J,⟨e⟩,⟨i⟩⟩ := b
  obtain ⟨z,⟨u,⟨p⟩⟩,t⟩ := lift_unit F a m s (show UnitObj I from ⟨J,⟨i.symm⟩⟩)
  exact ⟨z,u,⟨F.preimageIso (e ≪≫ (t y).some.symm)⟩,⟨p.symm⟩⟩

end Rigid
end ReturnComparison.Gaussian
