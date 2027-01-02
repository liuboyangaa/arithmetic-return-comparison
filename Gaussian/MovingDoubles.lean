import Gaussian.GenericInvariant

/-! Individual summands of a double may move independently. Even the
comparison across an isomorphism may carry a fresh twist. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace Grading
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
universe u v u' v'
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]

variable (R : Data C) {X Y : C}
open CategoryTheory.ObjectProperty
universe u'' v''
variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [Abelian D]
    {B : Type u''} [Category.{v''} B] [MonoidalCategory B] [Abelian B]
variable (F : C ⥤ D) [F.IsLocalization (torsion R).isoModSerre] [F.Additive]
    (unit : F.obj (𝟙_ C) ≅ 𝟙_ D)
    (m : ∀ X Y, F.obj (X ⊗ Y) ≅ F.obj X ⊗ F.obj Y)

structure Moving (B : Type u'') [Category.{v''} B] [MonoidalCategory B] [Abelian B]
    (D : Type u') [Category.{v'} D] [MonoidalCategory D] [Abelian D] where
  obj : B → D
  nonzero (X : B) : 𝟙 X ≠ 0 → 𝟙 (obj X) ≠ 0
  iso {X Y : B} : (X ≅ Y) → Twist (obj X) (obj Y)
  twice (X : B) : ∃ Y Z : D, Twist Y (obj X) ∧ Twist Z (obj X) ∧ Twist (obj (X ⊞ X)) (Y ⊞ Z)
  tensor (X Y : B) : Twist (obj (X ⊗ Y)) (obj X ⊗ obj Y)

theorem shifted_pair {Z : C} (u : Rel R Y X) (v : Rel R Z X) :
    Rel R (Y ⊞ Z) (X ⊞ X) := by
  constructor
  · rw [Arithmetic.plus R.additive,Arithmetic.plus R.additive]
    exact add_le_add u.1 v.1
  intro n h
  have p : High R n X := by
    intro j l
    have a := h j l
    rw [Arithmetic.plus (R.coefficients j)] at a
    linarith
  intro j l
  rw [Arithmetic.plus (R.coefficients j),u.2 n p j l,v.2 n p j l,zero_add]

include R F unit m in
theorem no_moving (a : Arithmetic.Chains B) (u : Moving B D) : False := by
  have := Localization.essSurj F (torsion R).isoModSerre
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  let w : B → C := fun A => F.objPreimage (u.obj A)
  let i (A : B) : F.obj (w A) ≅ u.obj A := F.objObjPreimageIso _
  have k : R.total (w (a.Q 0)) ≠ 0 := by
    intro t
    have z : IsZero (F.obj (w (a.Q 0))) :=
      (SerreClassLocalization.isZero_obj_iff F (torsion R) _).mpr t
    exact u.nonzero _ a.survives ((IsZero.iff_id_eq_zero _).mp (z.of_iso (i _).symm))
  have b := low_unit R k
  have step {X Y : C} {U V : D} (e : F.obj X ≅ U) (f : F.obj Y ≅ V) (h : Twist U V) :
      Rel R X Y := descend_adjust R F b (lift_twist F unit m e f h)
  obtain ⟨Y,Z,y,z,d⟩ := u.twice a.X
  have j := F.objObjPreimageIso Y
  have l := F.objObjPreimageIso Z
  have r : Rel R (w (a.X ⊞ a.X)) (w a.X ⊞ w a.X) :=
    chain R (step (i _) (F.mapBiprod _ _ ≪≫ biprod.mapIso j l) d)
      (shifted_pair R (step j (i a.X) y) (step l (i a.X) z))
  have p {Z U V : B} (e : Z ≅ U ⊗ V) : Rel R (w Z) (w U ⊗ w V) :=
    chain R (step (i _) (i _) (u.iso e)) (step (i _) (m _ _ ≪≫ (i U ⊗ᵢ i V)) (u.tensor U V))
  exact no_diagram R _ _ r (w ∘ a.P) (w ∘ a.Q) (fun j => p (a.first j))
    (fun j => p (a.second j)) k

end Grading
end ReturnComparison.Gaussian
