import Gaussian.RelativeSystem
import Gaussian.GaussianBundlePresentation

/-! Comparison after forgetting the tensor, the rank and all markings.
The Gaussian side is the original World construction. The other side
is an interface for the specified conclusions of relative closure. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace Counted
open CategoryTheory CategoryTheory.Limits GaussianFoundations GaussianFoundations.Converse
universe u v u' v' u'' v''
variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [BraidedCategory C]
  {A : Type u'} [Category.{v'} A] [Abelian A] [MonoidalCategory A]
  {D : Type u''} [Category.{v''} D] [Abelian D]
  {P : A ⥤ C} [P.PreservesMonomorphisms] [P.PreservesEpimorphisms]
  (L : Lin) [World L] (s : Relative P)

omit [Abelian A] in
include s in
theorem separate (h : Presented D) :
    (¬ Nonempty (D ≌ A)) ∧ (¬ Nonempty (D ≌ C)) ∧
    (¬ Nonempty (Dᵒᵖ ≌ A)) ∧ (¬ Nonempty (Dᵒᵖ ≌ C)) := by
  refine ⟨?_,?_,?_,?_⟩ <;> rintro ⟨e⟩
  · exact no_coherent_presentation s (h.transport e)
  · exact no_generic_presentation s (h.transport e)
  · exact no_coherent_presentation s (h.dual.transport e)
  · exact no_generic_presentation s (h.dual.transport e)

omit [Abelian A] in
include s in
theorem no_plain_equivalence :
    (¬ Nonempty (Obj L ≌ A)) ∧ (¬ Nonempty (Profile.Generic L ≌ C)) ∧
    (¬ Nonempty ((Obj L)ᵒᵖ ≌ A)) ∧ (¬ Nonempty ((Profile.Generic L)ᵒᵖ ≌ C)) :=
  ⟨(separate s (gaussian L)).1,(separate s (gaussian_generic L)).2.1,
    (separate s (gaussian L)).2.2.1,(separate s (gaussian_generic L)).2.2.2⟩

include s in
theorem no_bundle_equivalence (c : Covers (torsionFree (s.r ∘ P.obj)).ι) :
    ¬ Nonempty ((bundles L).FullSubcategory ≌ (torsionFree (s.r ∘ P.obj)).FullSubcategory) :=
  exclude_bundles s c (gaussian_bundles L)

include s in
theorem no_dense_comparison (F : Obj L ⥤ A)
    [F.PreservesMonomorphisms] [F.PreservesEpimorphisms] : ¬ Dense F :=
  fun h => no_coherent_presentation s ((gaussian L).push F h)

open CategoryTheory.ObjectProperty

omit [Abelian A] in
include s in
theorem no_serre_quotient (Q : ObjectProperty (Obj L)) [Q.IsSerreClass]
    (F : Obj L ⥤ D) [F.IsLocalization Q.isoModSerre] [F.Additive] :
    (¬ Nonempty (D ≌ A)) ∧ (¬ Nonempty (D ≌ C)) := by
  have := SerreClassLocalization.preservesFiniteLimits F Q
  have := SerreClassLocalization.preservesFiniteColimits F Q
  have := Localization.essSurj F Q.isoModSerre
  have k := separate s ((gaussian L).push F (of_surj _))
  exact ⟨k.1,k.2.1⟩

end Counted
end ReturnComparison.Gaussian
