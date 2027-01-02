import Gaussian.TensorLocalization
import Gaussian.QuotientTwists
import Mathlib.CategoryTheory.Localization.CalculusOfFractions.Preadditive

/-! The actual abelian monoidal Serre quotient, with its
localization and the comparison isomorphisms. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace Serre
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
universe u v u' v'
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]

open CategoryTheory.ObjectProperty
open Localization.Monoidal
variable (P : ObjectProperty C) [P.IsSerreClass] [P.isoModSerre.IsMonoidal]

abbrev Fiber := LocalizedMonoidal P.isoModSerre.Q P.isoModSerre (Iso.refl (P.isoModSerre.Q.obj (𝟙_ C)))

abbrev project : C ⥤ Fiber P := toMonoidalCategory P.isoModSerre.Q P.isoModSerre (Iso.refl (P.isoModSerre.Q.obj (𝟙_ C)))

instance : Preadditive (Fiber P) := inferInstanceAs (Preadditive P.isoModSerre.Localization)

instance : (project P).Additive := inferInstanceAs (P.isoModSerre.Q.Additive)

instance : Abelian (Fiber P) := SerreClassLocalization.abelian (project P) P

def unit : (project P).obj (𝟙_ C) ≅ 𝟙_ (Fiber P) :=
  (Functor.Monoidal.εIso (project P)).symm

def tensor (X Y : C) : (project P).obj (X ⊗ Y) ≅
    (project P).obj X ⊗ (project P).obj Y :=
  (Functor.Monoidal.μIso (project P) X Y).symm

theorem zero (X : C) : 𝟙 ((project P).obj X) = 0 ↔ P X := by
  rw [← IsZero.iff_id_eq_zero,SerreClassLocalization.isZero_obj_iff (project P) P]

end Serre
end ReturnComparison.Gaussian
