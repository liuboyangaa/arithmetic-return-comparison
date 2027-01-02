import Gaussian.Amplification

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

variable (s : Scale C)

include a m s in
theorem calibrate [F.EssSurj] (x y : D) (b : UnitObj (F.obj y)) :
    ∃ I, Nonempty (F.obj y ≅ (F.obj (𝟙_ D) ⊗ F.obj y) ⊗ I) ∧
      Nonempty (F.obj (x ⊗ y) ≅ (F.obj x ⊗ F.obj y) ⊗ I) := by
  let U := F.obj y
  let V := F.obj (𝟙_ D) ⊗ F.obj y
  let X := F.obj (x ⊗ y)
  let Y := F.obj x ⊗ F.obj y
  have c : UnitObj V := UnitObj.mul (unit_twist F m) b
  obtain ⟨n,l,r⟩ := enough (s.r X) (s.r Y) _ _ (s.pos_unit b) (s.pos_unit c)
  obtain ⟨I,t,⟨e⟩⟩ := amplify F a m x y n b
  refine ⟨I,compare_sizes s.add s.pos (b.division s.endos)
    ((c.mul t).division s.endos) n ?_ e⟩
  rcases le_total (s.r I) 1 with h|h
  · left
    rw [s.mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (s.pos _) h) l
  · right
    rw [s.mul]
    exact lt_of_lt_of_le r (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (s.pos _) h) (add_nonneg (Nat.cast_nonneg n) zero_le_one))

omit [Abelian C] in
def regroup (H X Y I : C) : H ⊗ ((X ⊗ Y) ⊗ I) ≅ X ⊗ ((H ⊗ Y) ⊗ I) :=
  (α_ H (X ⊗ Y) I).symm ≪≫
    (((α_ H X Y).symm ≪≫ ((β_ H X) ⊗ᵢ Iso.refl Y) ≪≫ α_ X H Y) ⊗ᵢ Iso.refl _) ≪≫
      α_ X _ I

include a m s in
theorem normalize [F.EssSurj] (x y : D) (b : UnitObj (F.obj y)) :
    Nonempty (F.obj (𝟙_ D) ⊗ F.obj (x ⊗ y) ≅ F.obj x ⊗ F.obj y) := by
  obtain ⟨I,⟨e⟩,⟨j⟩⟩ := calibrate F a m s x y b
  exact ⟨(Iso.refl _ ⊗ᵢ j) ≪≫ regroup _ _ _ I ≪≫ (Iso.refl _ ⊗ᵢ e.symm)⟩

end Rigid
end ReturnComparison.Gaussian
