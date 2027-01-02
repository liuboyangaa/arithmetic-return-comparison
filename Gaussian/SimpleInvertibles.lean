import Gaussian.GenericDivision
import Gaussian.GenericUnit
import Gaussian.CountableClasses

noncomputable section
namespace ReturnComparison.Gaussian
namespace Counted
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Rigid Grading
universe u v u' v'
variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [BraidedCategory C]

def laws (g : GenericRank C) : GenericUnit.Laws C where
  rank := g.r
  one := g.one
  product := g.mul
  zero X := ⟨fun e => by_contra fun m => (g.pos X m).ne' e,Arithmetic.vacuous g.add X⟩
  right X Y Z i _ := by
    have := g.mono Z
    exact (tensorRight Z).map_mono i
  left X Y Z q _ := by
    have := g.epi X
    have : Epi (q ▷ X) := (tensorRight X).map_epi q
    exact epi_of_epi_fac (BraidedCategory.braiding_naturality_left q X).symm

theorem simple_invertible (g : GenericRank C) {X : C} (a : UnitObj X) : Simple X := by
  obtain ⟨Y,⟨i⟩⟩ := a
  have := GenericUnit.simple (laws g)
  have := simple_obj (rightEquiv i).functor (𝟙_ C)
  exact Simple.of_iso (Y := (rightEquiv i).functor.obj (𝟙_ C)) (λ_ _).symm

variable {B : Type u'} [Category.{v'} B]

def visible (F : B ⥤ C) (r : C → ℝ) : Set ℝ :=
  {t | ∃ X S, UnitObj S ∧ Occurs (F.obj X) S ∧ r S = t}

theorem scarce (b : Presented B) (F : B ⥤ C)
    [F.PreservesMonomorphisms] [F.PreservesEpimorphisms] (g : GenericRank C) :
    (visible F g.r).Countable := by
  apply (countable_values b F g.add g.pos (Arithmetic.value_iso g.add)).mono
  rintro t ⟨X,S,i,k,r⟩
  exact ⟨X,S,simple_invertible g i,k,r⟩

end Counted
end ReturnComparison.Gaussian
