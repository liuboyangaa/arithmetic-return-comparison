import Gaussian.Embedding
import GaussianModel.LanglandsGroup.CountableCovers.Main

/-! Identification of the original predicate FiniteOver on the interval.
One direction must handle witnesses in a separate ambient model. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory Set Function Topology LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Galois
open GaussianFoundations.Motives.GaloisCurveConstruction
open GaussianFoundations.Motives (Onto)

variable {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L}
  (M : Cover Θ (.prod GalQ)) {F : IntermediateField ℚ Qbar}

theorem finite_layer [FiniteDimensional ℚ F] : FiniteOver Θ.field (layer M F) := by
  let U := F.fixingSubgroup.normalCore
  have o := ShtukaTheory.Galois.isOpen_normalCore F.fixingSubgroup_isOpen
  have : DiscreteTopology (GalQ ⧸ U) := QuotientGroup.discreteTopology o
  have : Finite (GalQ ⧸ U) := U.quotient_finite_of_isOpen o
  obtain ⟨D, E, eq, _⟩ := (Integers.facts (arithmeticExtension M) Θ.constants_le).quotient
    (QuotientGroup.mk' U) QuotientGroup.continuous_mk QuotientGroup.mk_surjective
  have i (A : SubField L) : A.image (.id L) = A := le_antisymm
    (by rintro _ _ _ ⟨_, m, rfl⟩; exact m) fun _ _ _ m => ⟨_, m, rfl⟩
  refine ⟨L, inferInstance, inferInstance, .id L, D, GalQ ⧸ U, inferInstance, inferInstance,
    inferInstance, inferInstance, ?_, ?_⟩
  · rw [i]
    exact ⟨E⟩
  · rw [i]
    intro ι _ X m
    obtain ⟨m, f⟩ := (interval_iff M F).mp m
    exact eq.mpr ⟨m,fun g e => f g (F.fixingSubgroup.normalCore_le
      ((QuotientGroup.eq_one_iff g).mp e))⟩

variable {W Y : Flow}

/-- Open map on the compact zero-time groups. -/
def atZero (q : Onto W Y) : W.ker →ₜ* Y.ker where
  toFun x := ⟨q x, (q.pos_hom _).trans x.property⟩
  map_one' := Subtype.ext (map_one q.hom)
  map_mul' x y := Subtype.ext (map_mul q.hom x.val y.val)
  continuous_toFun := (q.hom.continuous.comp continuous_subtype_val).subtype_mk _

theorem atZero_surjective (q : Onto W Y) : Surjective (atZero q) := by
  rintro ⟨y, m⟩
  obtain ⟨x,rfl⟩ := q.surjective y
  exact ⟨⟨x, (q.pos_hom _).symm.trans m⟩,rfl⟩

def atGal (q : Onto W (.prod GalQ)) : W.ker →ₜ* GalQ :=
  (Flow.snd GalQ).comp ((q.hom).comp ⟨W.ker.subtype,continuous_subtype_val⟩)

theorem atGal_open (q : Onto W (.prod GalQ)) : IsOpenQuotientMap (atGal q) := by
  apply MonoidHom.isOpenQuotientMap_of_isQuotientMap
  refine .of_surjective_continuous ?_ (atGal q).continuous
  intro g
  obtain ⟨x,h⟩ := q.surjective (Flow.inr GalQ g)
  refine ⟨⟨x,show W.pos x = 0 from (q.pos_hom _).symm.trans (by rw [h, Flow.pos_inr])⟩, ?_⟩
  change Flow.snd GalQ (q x) = g
  rw [h,Flow.snd_inr]

theorem finite_subfield {N : Cover Θ Y} [Finite Y.ker] (le : layer M F ≤ N.field) :
    FiniteDimensional ℚ F := by
  obtain ⟨W,K,q,r,h,m⟩ := common_cover M N
  have : DiscreteTopology Y.ker := Finite.instDiscreteTopology
  have op : IsOpen ((atZero r).toMonoidHom.ker : Set W.ker) :=
    (isOpen_discrete {1}).preimage (atZero r).continuous
  apply (InfiniteGalois.isOpen_iff_finite F).mp
  refine Subgroup.isOpen_mono (H₁ := (atZero r).toMonoidHom.ker.map (atGal q).toMonoidHom)
    ?_ ((atGal_open q).isOpenMap _ op)
  rintro _ ⟨w, hw, rfl⟩
  have e : r w.val = 1 := congrArg Subtype.val (show atZero r w = 1 from hw)
  have k : Flow.inr GalQ (atGal q w) = q w.val :=
    Flow.prod_ext ((Flow.pos_inr _).trans ((q.pos_hom _).trans w.property).symm)
      (Flow.snd_inr _)
  apply (interval_fixing M _ _).mpr
  intro ι _ X x
  change M.act (Flow.inr GalQ (atGal q w)) X = X
  rw [k, h.act ((intervalIso M F).property.2 x)]
  exact (m.mem.mp (le x)).2 w e

theorem finite_iff (F : IntermediateField ℚ Qbar) :
    FiniteOver Θ.field (layer M F) ↔ FiniteDimensional ℚ F := by
  refine ⟨fun h => ?_, fun _ => finite_layer M⟩
  obtain ⟨_, _, ab⟩ := CountablyMany.exists_absolute Θ
  obtain ⟨_, _, _, le⟩ := FiniteOver.exists_cover ab h
  exact finite_subfield M le

end ReturnComparison.Gaussian
