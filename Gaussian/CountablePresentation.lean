import Gaussian.FiniteSimpleSpectrum
import Mathlib.Data.Set.Countable

noncomputable section
namespace ReturnComparison.Gaussian
namespace Counted
open CategoryTheory CategoryTheory.Limits
universe u v u' v' w
variable {C : Type u} [Category.{v} C] {B : Type u'} [Category.{v'} B]

theorem Occurs.trans [Abelian C] {X Y Z : C} (h : Occurs X Y) (j : Occurs Y Z) : Occurs X Z := by
  obtain ⟨U,i,p,mi,ep⟩ := h
  obtain ⟨V,k,q,mk,eq⟩ := j
  exact ⟨pullback p k,pullback.fst p k ≫ i,pullback.snd p k ≫ q,inferInstance,inferInstance⟩

theorem Occurs.map {X Y : B} (h : Occurs X Y) (F : B ⥤ C)
    [F.PreservesMonomorphisms] [F.PreservesEpimorphisms] : Occurs (F.obj X) (F.obj Y) := by
  obtain ⟨U,i,p,mi,ep⟩ := h
  exact ⟨_,F.map i,F.map p,F.map_mono _,F.map_epi _⟩

theorem Occurs.iso {X Y : C} (e : X ≅ Y) : Occurs X Y :=
  ⟨X,𝟙 _,e.hom,inferInstance,inferInstance⟩

def Presented (B : Type u') [Category.{v'} B] : Prop :=
  ∃ U : ℕ → B, ∀ Y, ∃ n, Occurs (U n) Y

def Dense (F : B ⥤ C) : Prop := ∀ X, ∃ Y, Occurs (F.obj Y) X

theorem of_surj (F : B ⥤ C) [F.EssSurj] : Dense F :=
  fun X => ⟨F.objPreimage X,Occurs.iso (F.objObjPreimageIso X)⟩

theorem Presented.push [Abelian C] (h : Presented B) (F : B ⥤ C)
    [F.PreservesMonomorphisms] [F.PreservesEpimorphisms] (a : Dense F) : Presented C := by
  obtain ⟨U,t⟩ := h
  refine ⟨fun n => F.obj (U n),fun X => ?_⟩
  obtain ⟨Y,k⟩ := a X
  obtain ⟨n,j⟩ := t Y
  exact ⟨n,(j.map F).trans k⟩

theorem Presented.transport (h : Presented B) (e : B ≌ C) : Presented C :=
  by
    obtain ⟨U,t⟩ := h
    refine ⟨fun n => e.functor.obj (U n),fun X => ?_⟩
    obtain ⟨n,j⟩ := t (e.functor.objPreimage X)
    obtain ⟨W,i,p,mi,ep⟩ := j.map e.functor
    exact ⟨n,W,i,p ≫ (e.functor.objObjPreimageIso X).hom,mi,inferInstance⟩

theorem invariant (e : B ≌ C) : Presented B ↔ Presented C :=
  ⟨fun h => h.transport e, fun h => h.transport e.symm⟩

end Counted
end ReturnComparison.Gaussian
