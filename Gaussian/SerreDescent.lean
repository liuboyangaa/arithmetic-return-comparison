import Gaussian.RankSerre

/-! An additive numerical function vanishing on the Serre class
has equal values on all representatives of an isomorphism class. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace Serre
open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open scoped ZeroObject
universe u v u' v'
variable {C : Type u} [Category.{v} C] [Abelian C] {r : C → ℝ}
variable {P : ObjectProperty C} [P.IsSerreClass]
  {D : Type u'} [Category.{v'} D] [Preadditive D]
  (Q : C ⥤ D) [Q.IsLocalization P.isoModSerre] [Q.Additive]

theorem fraction {X Y : C} (a : Arithmetic.Additive r)
    (z : ∀ Z, P Z → r Z = 0) {f : X ⟶ Y} (h : P.isoModSerre f) : r X = r Y := by
  have m := h.1.isoModSerre_factorThruImage
  have n := h.2.isoModSerre_image_ι
  rw [epi_value (Abelian.factorThruImage f) a,mono_value (Abelian.image.ι f) a,
    z _ m.1,z _ n.2,zero_add,add_zero]

include Q in
theorem descend {X Y : C} (a : Arithmetic.Additive r)
    (z : ∀ Z, P Z → r Z = 0) (e : Q.obj X ≅ Q.obj Y) : r X = r Y := by
  obtain ⟨t,u⟩ := Localization.exists_leftFraction Q P.isoModSerre e.hom
  have s : IsIso (Q.map t.s) := Localization.inverts Q P.isoModSerre _ t.hs
  have p : IsIso (Q.map t.f) := by
    rw [← t.map_comp_map_s Q (Localization.inverts Q P.isoModSerre),← u]
    infer_instance
  have k := (SerreClassLocalization.isIso_map_iff Q P t.f).mp p
  exact (fraction a z k).trans (fraction a z t.hs).symm

end Serre
end ReturnComparison.Gaussian
