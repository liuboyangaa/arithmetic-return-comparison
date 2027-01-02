import Gaussian.CommonSource

noncomputable section
namespace ReturnComparison.Gaussian
namespace Counted
open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
universe u v u' v' u'' v''
variable {A : Type u} [Category.{v} A] [Abelian A] {D : Type u'} [Category.{v'} D] [Preadditive D]
  {C : Type u''} [Category.{v''} C] [Abelian C]
  (T : ObjectProperty A) [T.IsSerreClass]
  (L : A ⥤ D) [L.IsLocalization T.isoModSerre] [L.Additive]
  (P : A ⥤ C) [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  (h : P.kernel ≤ T) {X U : A}

include h in
theorem vanishes (f : X ⟶ U) (a : P.map f = 0) : L.map f = 0 := by
  apply (SerreClassLocalization.map_eq_zero_iff L T f).mpr
  apply h
  change IsZero (P.obj (Abelian.image f))
  rw [IsZero.iff_id_eq_zero]
  apply (cancel_epi (P.map (Abelian.factorThruImage f))).mp
  apply (cancel_mono (P.map (Abelian.image.ι f))).mp
  rw [Category.comp_id,comp_zero,zero_comp,← P.map_comp,Abelian.image.fac,a]

include h in
theorem survives [Simple (P.obj U)] (u : ¬ T U) (f : X ⟶ U) :
    L.map f = 0 ↔ P.map f = 0 := by
  refine ⟨?_,vanishes T L P h f⟩
  intro z
  by_contra m
  have := epi_of_nonzero_to_simple m
  have k : T (cokernel f) := h _ ((isZero_cokernel_of_epi (P.map f)).of_iso
    (PreservesCokernel.iso P f))
  have := (SerreClassLocalization.epi_map_iff L T f).mpr k
  apply u
  apply (SerreClassLocalization.isZero_obj_iff L T U).mp
  rw [IsZero.iff_id_eq_zero]
  exact (cancel_epi (L.map f)).mp (by rw [Category.comp_id,comp_zero,z])

end Counted
end ReturnComparison.Gaussian
