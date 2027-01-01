import Gaussian.AbsoluteContains

/-! Project the action upstairs to the original group by Galois
conjugacy in the small ambient field. -/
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

def LiesAbove (φ : Ext L Ω) (N : Cover Θ Z) (J : Cover (Θ.map φ.weak) Y)
    (y : Y) (z : Z) : Prop :=
  Z.pos z = Y.pos y ∧ ∀ (ι : Type) [Finite ι] (X : L.Sub ι), N.field X →
    J.act y (φ X) = φ (N.act z X)

theorem above_exists (i : Contains φ N J) (y : Y) :
    ∃! z, LiesAbove φ N J y z := by
  let u := Z.real (Y.pos y)
  obtain ⟨g,e⟩ := N.galExt.conjugate
    (φ.toFieldEmbedding.compPartialFieldEmb (N.act u))
    ((J.act y).comp (φ.toFieldEmbedding.toPartialFieldEmb N.field) i)
    (fun _ _ X m => (act_ext J.toAbove y m).trans (congrArg (φ ·)
      (Θ.cover.apply_eq N.toAbove (u := Y.toLine y) (u' := u)
        (Z.pos_real _).symm m)))
  have t : LiesAbove φ N J y (g.val * u) := by
    refine ⟨by rw [Z.pos_mul,Z.mem_ker.mp g.2,zero_add];exact Z.pos_real _,fun _ _ X m => ?_⟩
    rw [N.act.mul_apply _ _ m]
    exact e m
  refine ⟨_,t,fun z h => eq_of_act N (h.1.trans t.1.symm) fun ι _ X m =>
    φ.eq_iff.mp ((h.2 ι X m).symm.trans (t.2 ι X m))⟩

end Independent

end ReturnComparison.Gaussian
