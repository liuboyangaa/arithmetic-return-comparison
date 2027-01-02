import Gaussian.TorsionCollapse

noncomputable section
namespace ReturnComparison.Gaussian
namespace Counted
open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.MonoidalCategory Rigid
universe u v u' v' u'' v'' u₁ v₁ w w'
variable {A : Type u} [Category.{v} A] [Abelian A] [MonoidalCategory A]
  {D : Type u'} [Category.{v'} D] [Preadditive D]
  {C : Type u''} [Category.{v''} C] [Abelian C] [MonoidalCategory C] [BraidedCategory C]
  {B : Type u₁} [Category.{v₁} B] [Abelian B]
  {E : Type w} [Category.{w'} E] [Preadditive E]

theorem Presented.quotient (h : Presented B) (S : ObjectProperty B) [S.IsSerreClass]
    (F : B ⥤ E) [F.IsLocalization S.isoModSerre] [F.Additive] : Presented E := by
  let := SerreClassLocalization.abelian F S
  have := SerreClassLocalization.preservesFiniteLimits F S
  have := SerreClassLocalization.preservesFiniteColimits F S
  have := Localization.essSurj F S.isoModSerre
  exact h.push F (of_surj _)

variable {P : A ⥤ C} (s : Relative P)

omit [Abelian A] [Preadditive E] in
include s in
theorem generic_quotients (h : Presented E) (T : ObjectProperty C) [T.IsSerreClass]
    (L : C ⥤ D) [L.IsLocalization T.isoModSerre] [L.Additive]
    (a : Ideal T) (n : T ≠ ⊤) : ¬ Nonempty (E ≌ D) := by
  rintro ⟨e⟩
  exact generic_ideal s T L a n (h.transport e)

variable [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  (T : ObjectProperty A) [T.IsSerreClass]
  (L : A ⥤ D) [L.IsLocalization T.isoModSerre] [L.Additive] (a : Ideal T)

omit [Preadditive E] in
include s a L in
theorem coherent_quotients (h : Presented E) (n : T ≠ ⊤)
    (z : T ≤ Serre.null (s.r ∘ P.obj) ∨ Serre.null (s.r ∘ P.obj) ≤ T) :
    ¬ Nonempty (E ≌ D) := by
  rintro ⟨e⟩
  exact comparable_ideal s T L a n z (h.transport e)

omit [Preadditive E] in
include s a L in
theorem price [BraidedCategory A] [P.Monoidal]
    (b : torsionFree (s.r ∘ P.obj) (𝟙_ A)) (h : Presented E) (n : T ≠ ⊤)
    (e : E ≌ D) :
    (¬ T ≤ Serre.null (s.r ∘ P.obj)) ∧ (¬ Serre.null (s.r ∘ P.obj) ≤ T) ∧
    (∃ (K : A) (i : K ⟶ 𝟙_ A), Mono i ∧ T K ∧ s.r (P.obj K) = 1) ∧
    (∀ Z : D, ∃ Y, s.r (P.obj Y) = 0 ∧ Nonempty (Z ≅ L.obj Y)) := by
  have k := h.transport e
  refine ⟨fun t => comparable_ideal s T L a n (.inl t) k,
    fun t => comparable_ideal s T L a n (.inr t) k,rank_one_loss s b T L a k,?_⟩
  intro Z
  have := Localization.essSurj L T.isoModSerre
  obtain ⟨Y,j,⟨w⟩⟩ := torsion_representatives s b T L a k (L.objPreimage Z)
  exact ⟨Y,j,⟨(L.objObjPreimageIso Z).symm ≪≫ w⟩⟩

end Counted
end ReturnComparison.Gaussian
