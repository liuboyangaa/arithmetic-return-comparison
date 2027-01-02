import Gaussian.GradedQuotient
import Mathlib.CategoryTheory.Localization.Monoidal.Braided
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

noncomputable section
namespace ReturnComparison.Gaussian
namespace Grading
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
universe u v u' v'
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]

variable (R : Data C) {X Y : C} {m n : ℕ}
open CategoryTheory.ObjectProperty
omit [MonoidalCategory C] in
theorem defect {r : C → ℝ} (a : Arithmetic.Additive r) (f : X ⟶ Y) :
    r X + r (cokernel f) = r (kernel f) + r Y := by
  have t := Serre.epi_value (cokernel.π f) a
  have s : r (kernel (cokernel.π f)) = r (image f) :=
    Arithmetic.value_iso a (Abelian.imageIsoImage f)
  rw [s] at t
  rw [Arithmetic.pieces a f,t,add_assoc]

variable (prod : ∀ X Y, R.total (X ⊗ Y) = R.total X * R.total Y)
    (right : ∀ X : C, PreservesFiniteColimits (tensorLeft X))

include prod right in
theorem left_closed (U : C) (f : X ⟶ Y) (h : (torsion R).isoModSerre f) :
    (torsion R).isoModSerre (U ◁ f) := by
  have := right U
  have e : R.total X = R.total Y := Serre.fraction (P := torsion R) R.additive (fun _ t => t) h
  have v : R.total (cokernel (U ◁ f)) = 0 := by
    have p : R.total (cokernel f) = 0 := h.2
    have d : R.total (U ⊗ cokernel f) = R.total (cokernel (U ◁ f)) :=
      Arithmetic.value_iso R.additive (PreservesCokernel.iso (tensorLeft U) f)
    rw [← d,prod,p,mul_zero]
  refine ⟨?_,v⟩
  change R.total (kernel (U ◁ f)) = 0
  have t := defect R.additive (U ◁ f)
  rw [v,add_zero,prod,prod,e] at t
  exact add_right_cancel (t.symm.trans (zero_add _).symm)

include prod right in
theorem monoidal [BraidedCategory C] : (torsion R).isoModSerre.IsMonoidal where
  whiskerLeft U _ _ f h := left_closed R prod right U f h
  whiskerRight {X Y} f h U := by
    apply ((torsion R).isoModSerre.cancel_left_of_respectsIso (β_ U X).hom _).mp
    rw [← BraidedCategory.braiding_naturality_right]
    apply ((torsion R).isoModSerre.cancel_right_of_respectsIso _ (β_ U Y).hom).mpr
    exact left_closed R prod right U f h

end Grading
end ReturnComparison.Gaussian
