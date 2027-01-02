import Gaussian.HullTensor
import Gaussian.AllSubobjects

noncomputable section
namespace ReturnComparison.Gaussian
namespace Window
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits Counted
universe u v u' v'
variable {A : Type u} [Category.{v} A] [Abelian A] [MonoidalCategory A]
  {C : Type u'} [Category.{v'} C] [Abelian C]
  {X Y V W : A}

variable {U : ℕ → A}

def cuts (Z : (hull U).FullSubcategory) : Subobject Z ≃o Subobject Z.obj := by
  have := exact_limits U
  exact allSubobjects Z

def arrows (X Y : (hull U).FullSubcategory) : (X ⟶ Y) ≃ (X.obj ⟶ Y.obj) :=
  (hull U).fullyFaithfulι.homEquiv

def sections [(hull U).IsMonoidal] (Y : (hull U).FullSubcategory) :
    (𝟙_ (hull U).FullSubcategory ⟶ Y) ≃ (𝟙_ A ⟶ Y.obj) :=
  arrows _ _

open Rigid

theorem generic_rules (g : GenericRank A) : FlatRules g.r where
  nn := g.scale.pos
  add := g.add
  one := fun Z _ _ l => by_contra fun n => (g.pos Z n).ne' l
  product _ _ := fun Z _ _ l => by_contra fun n => (g.pos Z n).ne' l
  flat {_} _ := g.mono _
  right := g.epi

theorem generic_free (g : GenericRank A) (X : A) : torsionFree g.r X :=
  fun Z _ _ l => by_contra fun n => (g.pos Z n).ne' l

theorem generic_monoidal [BraidedCategory A] (g : GenericRank A) (V : ℕ → A) :
    (hull V).IsMonoidal :=
  monoidal (generic_rules g) V (fun _ => generic_free g _)

end Window
end ReturnComparison.Gaussian
