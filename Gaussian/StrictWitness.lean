import Gaussian.GenericInvariant

/-! The intrinsic strict-subobject test needs no place in
either category. Strictness is a relation on objects. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace Arithmetic
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
universe u v u' v'
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]


def Strict {E : Type*} [Category* E] (X Y : E) : Prop :=
  ∃ f : X ⟶ Y, Mono f ∧ ¬ Epi f

def Amplifies (Q : C) : Prop :=
  ∀ X Y, Strict X Y → Strict (Q ⊗ X) (Q ⊗ Y)

def Witness (C : Type u) [Category.{v} C] [MonoidalCategory C] [Abelian C] : Prop :=
  ∃ t : Chains C, Amplifies (t.Q 0)

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [Abelian D]

omit [MonoidalCategory C] [MonoidalCategory D] [Abelian C] [Abelian D] in
theorem strict_map (F : C ⥤ D) [F.Faithful] [F.PreservesMonomorphisms]
    {X Y : C} {U V : D} (e : F.obj X ≅ U) (t : F.obj Y ≅ V) (h : Strict X Y) :
    Strict U V := by
  obtain ⟨f,i,p⟩ := h
  let g := e.inv ≫ F.map f ≫ t.hom
  refine ⟨g,inferInstance,?_⟩
  intro k
  apply p
  apply F.epi_of_epi_map
  have a : F.map f = e.hom ≫ g ≫ t.inv := by simp [g]
  rw [a]
  infer_instance

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

theorem transfer (e : C ≌ D)
    (m : ∀ X Y, e.functor.obj (X ⊗ Y) ≅ e.functor.obj X ⊗ e.functor.obj Y)
    (s : Witness C) : Witness D := by
  obtain ⟨a,h⟩ := s
  refine ⟨a.map e.functor m,?_⟩
  intro X Y l
  have b := strict_map e.inverse (Iso.refl _) (Iso.refl _) l
  exact strict_map e.functor (m _ _ ≪≫ (Iso.refl _ ⊗ᵢ e.counitIso.app X))
    (m _ _ ≪≫ (Iso.refl _ ⊗ᵢ e.counitIso.app Y)) (h _ _ b)

theorem intrinsic (e : C ≌ D)
    (m : ∀ X Y, Nonempty (e.functor.obj (X ⊗ Y) ≅ e.functor.obj X ⊗ e.functor.obj Y)) :
    Witness C ↔ Witness D := by
  let k (X Y : C) := Classical.choice (m X Y)
  refine ⟨transfer e k, transfer e.symm ?_⟩
  intro X Y
  exact e.functor.preimageIso (e.counitIso.app _ ≪≫
    ((e.counitIso.app X).symm ⊗ᵢ (e.counitIso.app Y).symm) ≪≫
      (k (e.inverse.obj X) (e.inverse.obj Y)).symm)

end Arithmetic
end ReturnComparison.Gaussian
