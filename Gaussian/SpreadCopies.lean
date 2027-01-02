import Gaussian.InvertibleDivision

noncomputable section
namespace ReturnComparison.Gaussian
namespace Rigid
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CategoryTheory.Preadditive Arithmetic
universe u v u' v'
variable {C : Type u} [Category.{v} C] [Abelian C] {U V X Y Z : C}
variable [MonoidalCategory C]
open Grading

/-- Distribution on isomorphism classes suffices, in particular
for a category presented by an essentially surjective tensor functor. -/
def Sums (C : Type u) [Category.{v} C] [Abelian C] [MonoidalCategory C] : Prop :=
  ∀ X Y Z : C, Nonempty ((X ⊞ Y) ⊗ Z ≅ (X ⊗ Z) ⊞ (Y ⊗ Z))

variable {D : Type u'} [Category.{v'} D] [Abelian D]

omit [MonoidalCategory C] in
def mapped (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesBinaryBiproducts F]
    (U : C) (n : ℕ) : F.obj (copies U n) ≅ copies (F.obj U) n := by
  induction n with
  | zero => exact Iso.refl _
  | succ n k => exact F.mapBiprod U _ ≪≫ biprod.mapIso (Iso.refl _) k

def distribute (a : Sums C) (X : C) (n : ℕ) (Y : C) :
    copies X n ⊗ Y ≅ copies (X ⊗ Y) n := by
  induction n with
  | zero => exact Iso.refl _
  | succ n h => exact (a X _ Y).some ≪≫ biprod.mapIso (Iso.refl _) h

omit [MonoidalCategory C] in
def copiesIso (i : U ≅ V) (n : ℕ) : copies U n ≅ copies V n := by
  induction n with
  | zero => exact i
  | succ n d => exact biprod.mapIso i d

omit [MonoidalCategory C] in
def along {F : C ⥤ D} [F.PreservesZeroMorphisms] [PreservesBinaryBiproducts F]
    (i : U ≅ V) (n : ℕ) (X : C) :
    F.obj (copies U n ⊞ X) ≅ copies (F.obj V) n ⊞ F.obj X :=
  F.mapBiprod _ X ≪≫ biprod.mapIso
    (F.mapIso (copiesIso i n) ≪≫ mapped F _ n) (Iso.refl _)

variable [BraidedCategory C]
attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

theorem multiply (b : UnitObj Y) (U X : C) (n : ℕ) :
    Nonempty ((copies U n ⊞ X) ⊗ Y ≅ copies (U ⊗ Y) n ⊞ (X ⊗ Y)) := by
  obtain ⟨Z,⟨i⟩⟩ := b
  exact ⟨along (F := (rightEquiv i).functor) (Iso.refl U) n X⟩

end Rigid
end ReturnComparison.Gaussian
