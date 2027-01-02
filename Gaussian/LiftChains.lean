import Gaussian.GenericChains

noncomputable section
namespace ReturnComparison.Gaussian
namespace Arithmetic
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
universe u v u' v'
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [Abelian D]

structure Lift (F : C ⥤ D) where
  X : C
  P : ℕ → C
  Q : ℕ → C
  first (j : ℕ) : F.obj (P j) ≅ F.obj ((X ⊞ X) ⊗ P (j+1))
  second (j : ℕ) : F.obj (Q j) ≅ F.obj (P 0 ⊗ Q (j+1))
  survives : 𝟙 (F.obj (Q 0)) ≠ 0

def Chains.lift (a : Chains D) (F : C ⥤ D) [F.EssSurj]
    [F.PreservesZeroMorphisms] [PreservesBinaryBiproducts F]
    (mul : ∀ X Y, F.obj (X ⊗ Y) ≅ F.obj X ⊗ F.obj Y) : Lift F where
  X := F.objPreimage a.X
  P := F.objPreimage ∘ a.P
  Q := F.objPreimage ∘ a.Q
  first j := F.objObjPreimageIso _ ≪≫ a.first j ≪≫
    (((biprod.mapIso (F.objObjPreimageIso a.X).symm (F.objObjPreimageIso a.X).symm) ≪≫
      (F.mapBiprod _ _).symm) ⊗ᵢ (F.objObjPreimageIso _).symm) ≪≫ (mul _ _).symm
  second j := F.objObjPreimageIso _ ≪≫ a.second j ≪≫
    ((F.objObjPreimageIso _).symm ⊗ᵢ (F.objObjPreimageIso _).symm) ≪≫ (mul _ _).symm
  survives := by
    intro h
    apply a.survives
    let i := F.objObjPreimageIso (a.Q 0)
    change 𝟙 (F.obj (F.objPreimage (a.Q 0))) = 0 at h
    rw [← i.inv_hom_id,← Category.id_comp i.hom,h,zero_comp,comp_zero]

end Arithmetic
end ReturnComparison.Gaussian
