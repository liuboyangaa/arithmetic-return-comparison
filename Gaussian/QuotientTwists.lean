import Gaussian.TwistedObjects

/-! A map of isomorphism classes, even with independent twists on
tensor products and doubles, would give two impossible sequences
in the original category. -/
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

include R F unit m in
theorem no_assignment (a : Arithmetic.Chains B) (u : Assignment B D) : False := by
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
  have d : Rel R (w (a.X ⊞ a.X)) (w a.X ⊞ w a.X) :=
    descend_adjust R F b (lift_twist F unit m (i _) (F.mapBiprod _ _ ≪≫
      biprod.mapIso (i a.X) (i a.X)) (u.twice _))
  have p {Z U V : B} (e : Z ≅ U ⊗ V) : Rel R (w Z) (w U ⊗ w V) := by
    obtain ⟨j⟩ := u.iso e
    exact descend_adjust R F b (lift_twist F unit m (i Z ≪≫ j)
      (m _ _ ≪≫ (i U ⊗ᵢ i V)) (u.tensor U V))
  exact no_diagram R _ _ d (w ∘ a.P) (w ∘ a.Q) (fun j => p (a.first j))
    (fun j => p (a.second j)) k

end Grading
end ReturnComparison.Gaussian
