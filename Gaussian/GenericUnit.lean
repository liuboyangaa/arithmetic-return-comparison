import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Simple
import Mathlib.Basic.Real.Basic

/-! The generic tensor unit has no proper nonzero subobject.
Only the indicated consequences of tensor exactness and a
nondegenerate multiplicative rank are used. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace GenericUnit
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]

structure Laws (C : Type u) [Category.{v} C] [MonoidalCategory C] [Abelian C] where
  rank : C → ℝ
  one : rank (𝟙_ C) = 1
  zero (X : C) : rank X = 0 ↔ 𝟙 X = 0
  product (X Y : C) : rank (X ⊗ Y) = rank X * rank Y
  right (X Y Z : C) (i : X ⟶ Y) [Mono i] : Mono (i ▷ Z)
  left (X Y Z : C) (q : Y ⟶ Z) [Epi q] : Epi (X ◁ q)

theorem orthogonal (A : Laws C) {I Q : C} (i : I ⟶ 𝟙_ C) (q : 𝟙_ C ⟶ Q)
    [Mono i] [Epi q] (h : i ≫ q = 0) : 𝟙 (I ⊗ Q) = 0 := by
  have := A.right _ _ Q i
  have := A.left I _ _ q
  apply (cancel_epi (I ◁ q)).mp
  apply (cancel_mono (i ▷ Q)).mp
  simp only [Category.comp_id,comp_zero,zero_comp,whisker_exchange]
  apply (cancel_mono (λ_ Q).hom).mp
  rw [Category.assoc,leftUnitor_naturality,unitors_equal,← Category.assoc,
    rightUnitor_naturality,Category.assoc,h,comp_zero,zero_comp]

theorem simple (A : Laws C) : Simple (𝟙_ C) := by
  constructor
  intro I i hi
  constructor
  · intro u b
    have r : 𝟙 (𝟙_ C) = 0 :=
      (IsIso.inv_hom_id i).symm.trans ((congrArg (fun j => inv i ≫ j) b).trans (comp_zero))
    exact one_ne_zero (A.one.symm.trans ((A.zero _).mpr r))
  · intro b
    let q := cokernel.π i
    have r := (A.zero _).mpr (orthogonal A i q (cokernel.condition i))
    rw [A.product,mul_eq_zero] at r
    rcases r with l | l
    · exact False.elim (b (by rw [← Category.id_comp i,(A.zero I).mp l,zero_comp]))
    have t : cokernel.π i = 0 := by
      rw [← Category.comp_id (cokernel.π i),(A.zero _).mp l,comp_zero]
    have := Abelian.epi_of_cokernel_π_eq_zero i t
    exact isIso_of_mono_of_epi i

end GenericUnit
end ReturnComparison.Gaussian
