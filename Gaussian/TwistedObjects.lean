import Gaussian.IndependentTwists

/-! Even isolated objectwise choices of invertible factors are
allowed. No relations between these factors are required. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace Grading
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
universe u v u' v'
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]

variable (R : Data C) {X Y : C} {m n : ℕ}
open CategoryTheory.ObjectProperty
universe u'' v''
variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [Abelian D]
    {B : Type u''} [Category.{v''} B] [MonoidalCategory B] [Abelian B]

def Twist (V W : D) : Prop :=
  ∃ I J : D, Nonempty (V ≅ W ⊗ I) ∧ Nonempty (𝟙_ D ≅ I ⊗ J)

omit [Abelian D] in
theorem twist_iso {V W : D} (e : V ≅ W) : Twist V W :=
  ⟨𝟙_ D,𝟙_ D,⟨e ≪≫ (ρ_ W).symm⟩,⟨(λ_ (𝟙_ D)).symm⟩⟩

structure Assignment (B : Type u'') [Category.{v''} B] [MonoidalCategory B] [Abelian B]
    (D : Type u') [Category.{v'} D] [MonoidalCategory D] [Abelian D] where
  obj : B → D
  nonzero (U : B) : 𝟙 U ≠ 0 → 𝟙 (obj U) ≠ 0
  iso {U V : B} : (U ≅ V) → Nonempty (obj U ≅ obj V)
  twice (U : B) : Twist (obj (U ⊞ U)) (obj U ⊞ obj U)
  tensor (U V : B) : Twist (obj (U ⊗ V)) (obj U ⊗ obj V)

omit [Abelian C] [Abelian D] in
theorem lift_twist (F : C ⥤ D) [F.EssSurj]
    (unit : F.obj (𝟙_ C) ≅ 𝟙_ D)
    (m : ∀ X Y, F.obj (X ⊗ Y) ≅ F.obj X ⊗ F.obj Y)
    {V W : D} (p : F.obj X ≅ V) (q : F.obj Y ≅ W) (t : Twist V W) :
    Adjust F X Y := by
  obtain ⟨I,J,⟨e⟩,⟨b⟩⟩ := t
  exact ⟨F.objPreimage I,F.objPreimage J,
    ⟨p ≪≫ e ≪≫ (q.symm ⊗ᵢ (F.objObjPreimageIso I).symm) ≪≫ (m _ _).symm⟩,
    ⟨unit ≪≫ b ≪≫ ((F.objObjPreimageIso I).symm ⊗ᵢ
      (F.objObjPreimageIso J).symm) ≪≫ (m _ _).symm⟩⟩

end Grading
end ReturnComparison.Gaussian
