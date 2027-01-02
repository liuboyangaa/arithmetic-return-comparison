import Gaussian.GenericDivision
import Gaussian.WithoutPlaces

/-! Reverse objectwise twists, including a separate factor for every pair,
are impossible on both selected categories. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace Profile
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open GaussianFoundations GaussianFoundations.Converse GaussianFoundations.Statement
open Arithmetic
universe u v u' v'
variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [Abelian B]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [Abelian D]
  {A : Arithmetic.Measures B} (L : Lin) [World L]

theorem sums : Rigid.Sums (Obj L) := Rigid.sums

theorem generic_sums : Rigid.Sums (Generic L) := by
  let P := Grading.torsion (grading L)
  have := Localization.essSurj (Serre.project P) P.isoModSerre
  exact Rigid.descend_sums (sums L) (Serre.project P) (Serre.tensor P)

theorem reverse_twists [BraidedCategory B] (s : Rigid.System A)
    (b : Arithmetic.Action A) (h : ConstantTail A)
    (a : ∃ X, Neutral A X ∧ A.rank X = 1/2) :
    ¬ ∃ e : Obj L ≌ B, ∀ X Y, Grading.Twist (e.functor.obj (X ⊗ Y))
      (e.functor.obj X ⊗ e.functor.obj Y) := by
  rintro ⟨e,m⟩
  exact absolute L b h a ⟨e.symm,Rigid.inverse (sums L) (Rigid.scale s) e m⟩

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

theorem reverse_generic_twists [BraidedCategory D] (s : Rigid.GenericRank D)
    (h : ConstantTail A) (a : ∃ X, Neutral A X ∧ A.rank X = 1/2)
    (F : B ⥤ D) [F.Additive] (q : ∀ X Y, F.obj (X ⊗ Y) ≅ F.obj X ⊗ F.obj Y)
    (z : ∀ X, 𝟙 (F.obj X) = 0 → A.rank X = 0) :
    ¬ ∃ e : Generic L ≌ D, ∀ X Y, Grading.Twist (e.functor.obj (X ⊗ Y))
      (e.functor.obj X ⊗ e.functor.obj Y) := by
  rintro ⟨e,m⟩
  refine quotient_twists L h a F q z ⟨⟨e.inverse.obj,?_,fun i => ⟨e.inverse.mapIso i⟩,
    fun U => Grading.twist_iso (e.inverse.mapBiprod U U),
    Rigid.inverse (generic_sums L) s.scale e m⟩⟩
  intro X n p
  apply n
  exact e.inverse.map_injective (by rw [e.inverse.map_id,e.inverse.map_zero,p])

end Profile
end ReturnComparison.Gaussian
