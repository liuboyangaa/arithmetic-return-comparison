import Gaussian.ReflectTwists
import Gaussian.TwistedTowers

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
variable [BraidedCategory C]

omit [Abelian C] in
theorem opposite {X Y : C} (b : Twist X Y) : Twist Y X := by
  obtain ⟨I,J,⟨e⟩,⟨i⟩⟩ := b
  exact ⟨J,I,⟨(ρ_ Y).symm ≪≫ (Iso.refl _ ⊗ᵢ i) ≪≫
    (α_ Y I J).symm ≪≫ (e.symm ⊗ᵢ Iso.refl _)⟩,⟨i ≪≫ β_ I J⟩⟩

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

theorem inverse (a : Sums D) (s : Scale C) (e : D ≌ C)
    (m : ∀ X Y, Twist (e.functor.obj (X ⊗ Y)) (e.functor.obj X ⊗ e.functor.obj Y))
    (U V : C) :
    Twist (e.inverse.obj (U ⊗ V)) (e.inverse.obj U ⊗ e.inverse.obj V) := by
  apply reflect e.functor a m s
  exact opposite (twist_congr (Iso.refl _)
    ((e.counitIso.app U ⊗ᵢ e.counitIso.app V) ≪≫ (e.counitIso.app _).symm) (m _ _))

end Rigid
end ReturnComparison.Gaussian
