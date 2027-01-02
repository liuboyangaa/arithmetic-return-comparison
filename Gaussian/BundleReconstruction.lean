import Gaussian.CoveredSubcategory

noncomputable section
namespace ReturnComparison.Gaussian
namespace Counted
open CategoryTheory CategoryTheory.Limits
universe u v u' v'
variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B]
variable (J : B ⥤ A) [J.Full] [J.Faithful] (c : Covers J) (s : Hereditary J)

include c s in
theorem from_bundles (h : ExtremalPresentation B) : Presented A := by
  obtain ⟨U,t⟩ := h
  refine ⟨fun n => J.obj (U n), fun X => ?_⟩
  obtain ⟨Y,q,eq⟩ := c X
  obtain ⟨n,W,i,p,mi,ep⟩ := t Y
  have := to_epi J s p
  exact ⟨n,J.obj W,J.map i,J.map p ≫ q,covered_mono J c i,inferInstance⟩

include c s in
theorem to_bundles (h : Presented A) : ExtremalPresentation B := by
  obtain ⟨U,t⟩ := h
  choose V q hq using fun n => c (U n)
  refine ⟨V,fun X => ?_⟩
  obtain ⟨n,W,i,p,mi,ep⟩ := t (J.obj X)
  have h : Occurs (J.obj (V n)) (U n) := ⟨_,𝟙 _,q n,inferInstance,hq n⟩
  obtain ⟨Y,k,b,mk,eb⟩ := h.trans ⟨W,i,p,mi,ep⟩
  obtain ⟨Z,⟨e⟩⟩ := s k
  refine ⟨n,Z,J.preimage (e.hom ≫ k),J.preimage (e.hom ≫ b),J.mono_of_mono_map ?_,
    reflect_extremal J c _ ?_⟩ <;> rw [J.map_preimage] <;> infer_instance

include c s in
/-- No exact structure on the subcategory is part of the invariant.
In particular an arbitrary categorical epimorphism of bundles need not
be an epimorphism in the ambient abelian category. -/
theorem bundle_reconstruction : Presented A ↔ ExtremalPresentation B :=
  ⟨to_bundles J c s,from_bundles J c s⟩

end Counted
end ReturnComparison.Gaussian
