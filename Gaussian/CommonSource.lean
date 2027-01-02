import Gaussian.TorsionQuotients

noncomputable section
namespace ReturnComparison.Gaussian
namespace Counted
open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
universe u v u' v'
variable {A : Type u} [Category.{v} A] [Abelian A] {D : Type u'} [Category.{v'} D]
  (T : ObjectProperty A) [T.IsSerreClass]
  (L : A ⥤ D) [L.IsLocalization T.isoModSerre]
  {X U : A}

include T in
theorem clear_source {W : D} (i : W ⟶ L.obj X) :
    ∃ (V : A) (f : V ⟶ X) (e : L.obj V ≅ W), e.hom ≫ i = L.map f := by
  have := Localization.essSurj L T.isoModSerre
  let b := L.objObjPreimageIso W
  obtain ⟨t,h⟩ := Localization.exists_rightFraction L T.isoModSerre (b.hom ≫ i)
  have := Localization.inverts L T.isoModSerre _ t.hs
  refine ⟨_,t.f,asIso (L.map t.s) ≪≫ b,?_⟩
  change (L.map t.s ≫ b.hom) ≫ i = _
  rw [Category.assoc,h]
  exact t.map_s_comp_map L (Localization.inverts L T.isoModSerre)

include T in
theorem common_source (a : Occurs (L.obj X) (L.obj U)) :
    ∃ (W : A) (f : W ⟶ X) (g : W ⟶ U), Mono (L.map f) ∧ Epi (L.map g) := by
  obtain ⟨Y,i,p,mi,ep⟩ := a
  obtain ⟨V,k,e,h⟩ := clear_source T L i
  obtain ⟨t,j⟩ := Localization.exists_rightFraction L T.isoModSerre (e.hom ≫ p)
  have := Localization.inverts L T.isoModSerre _ t.hs
  refine ⟨_,t.s ≫ k,t.f,?_,?_⟩
  · rw [L.map_comp,← h]
    infer_instance
  · rw [← t.map_s_comp_map L (Localization.inverts L T.isoModSerre),← j]
    infer_instance

end Counted
end ReturnComparison.Gaussian
