import Gaussian.SpreadCopies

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

structure Scale (C : Type u) [Category.{v} C] [Abelian C] [MonoidalCategory C] where
  r : C → ℝ
  add : Arithmetic.Additive r
  pos : ∀ X, 0 ≤ r X
  one : r (𝟙_ C) = 1
  mul : ∀ X Y, r (X ⊗ Y) = r X * r Y
  endos : Division (𝟙_ C)

omit [BraidedCategory C] in
theorem Scale.pos_unit (s : Scale C) (a : UnitObj X) : 0 < s.r X := by
  obtain ⟨Y,⟨e⟩⟩ := a
  have t := value_iso s.add e
  rw [s.one,s.mul] at t
  refine lt_of_le_of_ne (s.pos _) ?_
  intro h
  rw [← h,zero_mul] at t
  exact zero_ne_one t

include a m in
theorem amplify (x y : D) (n : ℕ) (b : UnitObj (F.obj y)) :
    ∃ I, UnitObj I ∧ Nonempty
      (copies (F.obj y) n ⊞ F.obj (x ⊗ y) ≅
        copies ((F.obj (𝟙_ D) ⊗ F.obj y) ⊗ I) n ⊞ ((F.obj x ⊗ F.obj y) ⊗ I)) := by
  let W := copies (𝟙_ D) n ⊞ x
  obtain ⟨I,J,⟨i⟩,⟨j⟩⟩ := m W y
  have k : UnitObj I := ⟨J,⟨j.symm⟩⟩
  let l : F.obj (W ⊗ y) ≅ copies (F.obj y) n ⊞ F.obj (x ⊗ y) :=
    F.mapIso ((a _ _ y).some ≪≫ biprod.mapIso (distribute a _ _ _) (Iso.refl _)) ≪≫
      along (F := F) (λ_ y) n _
  let r : F.obj W ⊗ F.obj y ≅
      copies (F.obj (𝟙_ D) ⊗ F.obj y) n ⊞ (F.obj x ⊗ F.obj y) :=
    (along (F := F) (Iso.refl (𝟙_ D)) n x ⊗ᵢ Iso.refl _) ≪≫ (multiply b _ _ _).some
  exact ⟨I,k,⟨l.symm ≪≫ i ≪≫ (r ⊗ᵢ Iso.refl _) ≪≫ (multiply k _ _ _).some⟩⟩

end Rigid
end ReturnComparison.Gaussian
