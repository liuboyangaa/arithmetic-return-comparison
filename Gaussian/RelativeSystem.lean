import Gaussian.SubcategoryTransport
import Gaussian.RelativeAbundance

noncomputable section
namespace ReturnComparison.Gaussian
namespace Counted
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Rigid
universe u v u' v' u'' v''
variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [BraidedCategory C]
  {A : Type u'} [Category.{v'} A] [Abelian A] [MonoidalCategory A]
  {B : Type u''} [Category.{v''} B]

/-- Fragment of ATC I. The line can be any object with generic fiber
the unit. The rank of a coherent object is read on its generic fiber. -/
structure Relative (P : A ⥤ C) where
  r : C → ℝ
  add : Arithmetic.Additive r
  pos : ∀ X, 𝟙 X ≠ 0 → 0 < r X
  mul : ∀ X Y, r (X ⊗ Y) = r X * r Y
  left : ∀ T : C, (tensorRight T).PreservesMonomorphisms
  right : ∀ T : C, (tensorRight T).PreservesEpimorphisms
  tensor : ∀ X Y, P.obj (X ⊗ Y) ≅ P.obj X ⊗ P.obj Y
  line : ∃ H, Nonempty (P.obj H ≅ 𝟙_ C)
  ranks : ∀ t : ℝ, 0 < t → ∃ X, UnitObj X ∧ r (P.obj X) = t

variable {P : A ⥤ C} (s : Relative P)

omit [BraidedCategory C] [Abelian A] in
theorem Relative.normalized : s.r (𝟙_ C) = 1 := by
  obtain ⟨X,_,h⟩ := s.ranks 1 one_pos
  have k := Arithmetic.value_iso s.add (λ_ (P.obj X))
  rwa [s.mul,h,mul_one] at k

def Relative.rank : GenericRank C :=
  ⟨s.r,s.add,s.pos,s.normalized,s.mul,s.left,s.right⟩

def Relative.unit : P.obj (𝟙_ A) ≅ 𝟙_ C :=
  let H := s.line.choose
  let e := s.line.choose_spec.some
  (ρ_ _).symm ≪≫ (Iso.refl _ ⊗ᵢ e.symm) ≪≫ (s.tensor _ H).symm ≪≫
    P.mapIso (λ_ H) ≪≫ e

omit [Abelian A] in
include s in
theorem no_generic_presentation : ¬ Presented C :=
  generic_unpresented P s.unit s.tensor s.rank s.ranks

variable [P.PreservesMonomorphisms] [P.PreservesEpimorphisms]

omit [Abelian A] in
include s in
theorem no_coherent_presentation : ¬ Presented A :=
  unpresented P s.unit s.tensor s.rank s.ranks

include s in
theorem no_bundle_presentation (c : Covers (torsionFree (s.r ∘ P.obj)).ι) :
    ¬ ExtremalPresentation (torsionFree (s.r ∘ P.obj)).FullSubcategory :=
  fun h => no_coherent_presentation s (from_bundles _ c (tf_closed _) h)

include s in
theorem exclude_bundles (c : Covers (torsionFree (s.r ∘ P.obj)).ι)
    (h : ExtremalPresentation B) :
    ¬ Nonempty (B ≌ (torsionFree (s.r ∘ P.obj)).FullSubcategory) := by
  rintro ⟨e⟩
  exact no_coherent_presentation s (from_bundles _ (c.pre e.functor)
    (Hereditary.pre (tf_closed _) e.functor) h)

end Counted
end ReturnComparison.Gaussian
