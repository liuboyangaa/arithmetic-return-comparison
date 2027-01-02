import Gaussian.PairSum
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

noncomputable section
namespace ReturnComparison.Gaussian
namespace Direct
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
universe v u v' u'
variable {C : Type u} [Category.{v} C] [Abelian C] {E : C}
  {X Y Z : Subobject E}

theorem retract (p : X ⊓ Y = ⊥) (q : X ⊔ Y = ⊤) :
    ∃ a : E ⟶ X, X.arrow ≫ a = 𝟙 _ ∧ Y.arrow ≫ a = 0 := by
  let i := biprod.desc X.arrow Y.arrow
  have : IsIso i := iso p q
  have h : X.arrow = biprod.inl ≫ i := (biprod.inl_desc ..).symm
  have k : Y.arrow = biprod.inr ≫ i := (biprod.inr_desc ..).symm
  refine ⟨inv i ≫ biprod.fst,?_,?_⟩
  · rw [h,Category.assoc,IsIso.hom_inv_id_assoc,biprod.inl_fst]
  · rw [k,Category.assoc,IsIso.hom_inv_id_assoc,biprod.inr_fst]

theorem sum_one (p : X ⊓ Y = ⊥) (q : X ⊔ Y = ⊤) :
    ∃ (a : E ⟶ X) (b : E ⟶ Y), a ≫ X.arrow + b ≫ Y.arrow = 𝟙 E := by
  obtain ⟨a,h,k⟩ := retract p q
  obtain ⟨b,h',k'⟩ := retract ((inf_comm ..).trans p) ((sup_comm ..).trans q)
  refine ⟨a,b,sub_eq_zero.mp (joint q _ ?_ ?_)⟩
  · rw [comp_sub,comp_add,← Category.assoc,← Category.assoc,h,k']
    simp
  · rw [comp_sub,comp_add,← Category.assoc,← Category.assoc,k,h']
    simp

variable {D : Type u'} [Category.{v'} D] [Preadditive D] (F : C ⥤ D) [F.Additive]

theorem mapped_joint (p : X ⊓ Y = ⊥) (q : X ⊔ Y = ⊤) {A : D} (g : F.obj E ⟶ A)
    (h : F.map X.arrow ≫ g = 0) (k : F.map Y.arrow ≫ g = 0) : g = 0 := by
  obtain ⟨a,b,e⟩ := sum_one p q
  have s := congrArg (fun f => F.map f ≫ g) e
  rw [F.map_add,F.map_comp,F.map_comp,add_comp,Category.assoc,Category.assoc,h,k] at s
  simpa using s.symm

end Direct
end ReturnComparison.Gaussian
