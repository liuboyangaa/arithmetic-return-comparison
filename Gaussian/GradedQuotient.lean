import Gaussian.GradedExclusion
import Gaussian.LiftChains
import Gaussian.SerreDescent

/-! The obstruction descends to *any* abelian implementation of
the Serre quotient with objectwise tensor compatibility. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace Grading
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
universe u v u' v'
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]

variable (R : Data C) {X Y : C} {m n : ℕ}
open CategoryTheory.ObjectProperty
variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [Abelian D]

def torsion (R : Data C) : ObjectProperty C := Serre.null R.total

instance (R : Data C) : (torsion R).IsSerreClass :=
  Serre.is_serre R.additive R.nonneg

variable (F : C ⥤ D) [F.IsLocalization (torsion R).isoModSerre] [F.Additive]

omit [MonoidalCategory D] in
theorem representative (e : F.obj X ≅ F.obj Y) : Rel R X Y := by
  have a : R.total X = R.total Y := Serre.descend (P := torsion R) F R.additive
    (fun _ h => h) e
  refine ⟨a.ge,fun n p j l => ?_⟩
  have b := Serre.descend (P := torsion R) F (R.coefficients j)
    (fun Z h => (R.detects Z).mp h j) e
  exact b.trans (p j l)

include R

omit [MonoidalCategory D] in
theorem no_lift (t : Arithmetic.Lift F) : False := by
  have k : R.total (t.Q 0) ≠ 0 := fun h => t.survives
    ((IsZero.iff_id_eq_zero _).mp ((SerreClassLocalization.isZero_obj_iff F (torsion R) _).mpr h))
  exact no_chains R t.X t.P t.Q (fun j => representative R F (t.first j))
    (fun j => representative R F (t.second j)) k

theorem no_quotient_chains (mul : ∀ X Y,
    F.obj (X ⊗ Y) ≅ F.obj X ⊗ F.obj Y) (t : Arithmetic.Chains D) : False := by
  have := Localization.essSurj F (torsion R).isoModSerre
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  exact no_lift R F (t.lift F mul)

end Grading
end ReturnComparison.Gaussian
