import Gaussian.AboveProjection

/-! Continuity and multiplication for the map induced by restriction
after changing the ambient linear space. -/
noncomputable section
namespace ReturnComparison.Gaussian
open AbelianMotives AbelianMotives.BaseExistence₄
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives
open GaussianFoundations.Integers (Cover Realisation placesOver)
open MeasureTheory Filter LanglandsGroupTheory Topology
open ShtukaTheory.ModelOverPrimes
open Grand (Arith thetaCode matrices)
open Maass RankTwoForms.Planes
open GaussianFoundations.Motives.GaloisCurveConstruction
open GaussianFoundations.Galois
open GaussianFoundations.Integers.Absolute
namespace Independent
variable {L Ω : Lin} [World L] [World Ω] {Z Y : Flow} {Θ : Integers.Theta L}
    {N : Cover Θ Z} {φ : Ext L Ω} {J : Cover (Θ.map φ.weak) Y}
    {γ : Z →ₜ* ShtukaTheory.GalQ}

theorem continuous_above (i : Contains φ N J) :
    ∃ q : Y →ₜ* Z, ∀ y, LiesAbove φ N J y (q y) := by
  choose r h using fun y => (above_exists i y).exists
  have m (y w : Y) : r (y*w) = r y * r w := by
    refine (above_exists i (y*w)).unique (h _) ⟨?_,fun ι _ X l => ?_⟩
    · rw [Z.pos_mul,(h y).1,(h w).1,Y.pos_mul]
    · rw [J.act.mul_apply _ _ (i l),(h y).2 ι X l,N.act.mul_apply _ _ l,
        (h w).2 ι _ (N.act.mem _ l)]
  refine ⟨⟨MonoidHom.mk' r m,show Continuous r from ?_⟩,h⟩
  refine continuous_iff_ultrafilter.mpr fun y l t => ?_
  have k := (Y.continuous_pos.tendsto y).mono_left t
  obtain ⟨z,_,(a : Tendsto r l _)⟩ := (Z.isCompact_preimage_pos
    (isCompact_closedBall (Y.pos y) 1)).ultrafilter_le_nhds' (l.map r)
      (by simpa [Set.preimage,fun u => (h u).1] using k (Metric.closedBall_mem_nhds _ one_pos))
  suffices z = r y by rwa [← this]
  refine (above_exists i y).unique ⟨tendsto_nhds_unique ((Z.continuous_pos.tendsto z).comp a)
    (by simpa only [Function.comp_def,fun u => (h u).1] using k),fun ι _ X b => ?_⟩ (h _)
  exact tendsto_nhds_unique (((J.act.continuous (i b)).tendsto y).mono_left t)
    (((φ.continuous.comp (N.act.continuous b)).tendsto z).comp a |>.congr
      (fun u => ((h u).2 ι X b).symm))

end Independent

end ReturnComparison.Gaussian
