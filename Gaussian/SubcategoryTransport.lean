import Gaussian.BundleReconstruction
import Mathlib.CategoryTheory.Abelian.Opposite

noncomputable section
namespace ReturnComparison.Gaussian
namespace Counted
open CategoryTheory CategoryTheory.Limits
universe u v u' v' u'' v''
variable {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]
  {D : Type u''} [Category.{v''} D]

theorem Covers.pre {J : B ⥤ A} (c : Covers J) (F : D ⥤ B) [F.EssSurj] :
    Covers (F ⋙ J) := by
  intro X
  obtain ⟨Y,p,h⟩ := c X
  exact ⟨F.objPreimage Y,(J.mapIso (F.objObjPreimageIso Y)).hom ≫ p,inferInstance⟩

theorem Hereditary.pre {J : B ⥤ A} (s : Hereditary J) (F : D ⥤ B) [F.EssSurj] :
    Hereditary (F ⋙ J) := by
  intro X Y i h
  obtain ⟨Z,⟨e⟩⟩ := s (Y := F.obj Y) i
  exact ⟨F.objPreimage Z,⟨J.mapIso (F.objObjPreimageIso Z) ≪≫ e⟩⟩

theorem Presented.dual [Abelian A] (h : Presented A) : Presented Aᵒᵖ := by
  obtain ⟨U,t⟩ := h
  refine ⟨fun n => Opposite.op (U n),fun X => ?_⟩
  obtain ⟨n,W,i,p,mi,ep⟩ := t X.unop
  have a : Occurs (Opposite.op (U n)) (Opposite.op W) :=
    ⟨_,𝟙 _,i.op,inferInstance,inferInstance⟩
  exact ⟨n,a.trans ⟨_,p.op,𝟙 _,inferInstance,inferInstance⟩⟩

def torsionFree [Abelian A] (r : A → ℝ) : ObjectProperty A :=
  fun X => ∀ ⦃Y : A⦄ (i : Y ⟶ X) [Mono i], r Y = 0 → 𝟙 Y = 0

theorem tf_closed [Abelian A] (r : A → ℝ) : Hereditary (torsionFree r).ι := by
  intro X Y i mi
  have h : torsionFree r X := by
    intro Z k mk t
    exact Y.property (k ≫ i) t
  exact ⟨⟨X,h⟩,⟨Iso.refl _⟩⟩

end Counted
end ReturnComparison.Gaussian
