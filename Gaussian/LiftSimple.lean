import Gaussian.SurvivingSimple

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

theorem lift_detected [Simple (P.obj U)] (u : ¬ T U)
    (d : ∀ {Y} (g : Y ⟶ U), L.map g = 0 ↔ P.map g = 0)
    (a : Occurs (L.obj X) (L.obj U)) : Occurs (P.obj X) (P.obj U) := by
  obtain ⟨W,f,g,m,b⟩ := common_source T L a
  have nz : P.map g ≠ 0 := by
    intro j
    have z := (d g).mpr j
    apply u
    apply (SerreClassLocalization.isZero_obj_iff L T U).mp
    rw [IsZero.iff_id_eq_zero]
    exact (cancel_epi (L.map g)).mp (by rw [Category.comp_id,comp_zero,z])
  have := epi_of_nonzero_to_simple nz
  let e := factorThruImage f
  have t : Mono (L.map e) := mono_of_mono_fac
    ((L.map_comp e (image.ι f)).symm.trans (L.congr_map (image.fac f)))
  have j : L.map (kernel.ι e) = 0 := by
    apply (cancel_mono (L.map e)).mp
    rw [← L.map_comp,kernel.condition,L.map_zero,zero_comp]
  have k : P.map (kernel.ι e ≫ g) = 0 :=
    (d _).mp (by rw [L.map_comp,j,zero_comp])
  have z : kernel.ι (P.map e) ≫ P.map g = 0 := by
    rw [← PreservesKernel.iso_inv_ι P e,Category.assoc,← P.map_comp,k,comp_zero]
  exact ⟨_,P.map (image.ι f),Abelian.epiDesc (P.map e) (P.map g) z,
    P.map_mono _,epi_of_epi_fac (Abelian.comp_epiDesc _ _ z)⟩

include h in
theorem lift_simple [Simple (P.obj U)] (u : ¬ T U)
    (a : Occurs (L.obj X) (L.obj U)) : Occurs (P.obj X) (P.obj U) :=
  lift_detected T L P u (fun g => survives T L P h u g) a

end Counted
end ReturnComparison.Gaussian
