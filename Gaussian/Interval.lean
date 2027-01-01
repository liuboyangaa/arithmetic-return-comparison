import Gaussian.Minimum

/-! The actual lattice of intermediate Gaussian subfields of a product
cover, including those that are not normal and those of infinite degree.
The product presentation itself specifies the identification with GalQ. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory Set
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Galois

variable {L : Lin} [World L] {Θ : Integers.Theta L}
  (M : Cover Θ (.prod GalQ))

def arithmeticExtension : GalExt Θ.field M.field GalQ where
  toFun g := M.act (Flow.inr GalQ g)
  mem g := M.act.mem _
  one_apply h := by rw [map_one, M.act.one_apply h]
  mul_apply g h _ m := by rw [map_mul, M.act.mul_apply _ _ m]
  continuous m := (M.act.continuous m).comp (Flow.inr GalQ).continuous
  faithful g h := by
    have m := congrArg (Flow.snd GalQ) (M.faithful _ (Flow.pos_inr g) h)
    simpa using m
  fixed_iff := by
    intro ι _ X
    rw [← M.fixed_eq, M.act.fixed_apply]
    refine ⟨fun ⟨m,h⟩ => ⟨m, fun g => h _ (Flow.pos_inr g)⟩,
      fun ⟨m,h⟩ => ⟨m, fun z p => ?_⟩⟩
    have e : Flow.inr GalQ (Flow.snd GalQ z) = z :=
      Flow.prod_ext ((Flow.pos_inr _).trans p.symm) (Flow.snd_inr _)
    simpa only [e] using h (Flow.snd GalQ z)

variable {K N : SubField L} (E : GalExt K N GalQ)
  {ι : Type} [Finite ι] {X : L.Sub ι}

def heldInterval (H : Subgroup GalQ) : Set.Icc K N :=
  ⟨Integers.fixedBy E H, le_fixedBy E H, fun _ _ _ m => ((fixedBy_apply E H).mp m).1⟩

def holders (F : Set.Icc K N) : ClosedSubgroup GalQ where
  carrier := {g | ∀ (κ : Type) [Finite κ] (Y : L.Sub κ), F.val Y → E g Y = Y}
  one_mem' _ _ _ h := E.one_apply (F.property.2 h)
  mul_mem' := by
    intro g h a b κ _ Y m
    rw [E.mul_apply _ _ (F.property.2 m), a κ Y m, b κ Y m]
  inv_mem' := by
    intro g a κ _ Y m
    have e := E.mul_apply g g⁻¹ (F.property.2 m)
    rw [mul_inv_cancel, E.one_apply (F.property.2 m), a κ Y m] at e
    exact e.symm
  isClosed' := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun κ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun m => isClosed_eq (E.continuous (F.property.2 m)) continuous_const

theorem holder_iff {F : Set.Icc K N} {g : GalQ} : g ∈ holders E F ↔
    ∀ (κ : Type) [Finite κ] (Y : L.Sub κ), F.val Y → E g Y = Y := Iff.rfl

theorem holders_held (facts : E.Facts) (H : ClosedSubgroup GalQ) :
    holders E (heldInterval E H.toSubgroup) = H := by
  ext g
  change g ∈ holders E (heldInterval E H.toSubgroup) ↔ g ∈ H
  rw [holder_iff]
  exact ⟨fun m => facts.subgroup H.isClosed' fun ι _ Y h s =>
    m ι Y ((fixedBy_apply E _).mpr ⟨h,s⟩), fun h _ _ _ m => ((fixedBy_apply E _).mp m).2 _ h⟩

theorem held_holders (facts : E.Facts) (F : Set.Icc K N) :
    heldInterval E (holders E F).toSubgroup = F := by
  apply Subtype.ext
  apply le_antisymm
  · intro ι _ X h
    obtain ⟨m,k⟩ := (fixedBy_apply E _).mp h
    exact facts.intermediate F.property.1 F.property.2 m fun g f =>
      k g ((holder_iff E).mpr f)
  · intro ι _ X m
    exact (fixedBy_apply E _).mpr ⟨F.property.2 m, fun _ h => (holder_iff E).mp h ι X m⟩

def subgroupInterval (facts : E.Facts) :
    (ClosedSubgroup GalQ)ᵒᵈ ≃o Set.Icc K N where
  toFun H := heldInterval E (OrderDual.ofDual H).toSubgroup
  invFun F := OrderDual.toDual (holders E F)
  left_inv H := congrArg OrderDual.toDual (holders_held E facts (OrderDual.ofDual H))
  right_inv := held_holders E facts
  map_rel_iff' := by
    intro A B
    change Integers.fixedBy E (OrderDual.ofDual A).toSubgroup ≤ Integers.fixedBy E (OrderDual.ofDual B).toSubgroup ↔
      (OrderDual.ofDual B) ≤ (OrderDual.ofDual A)
    constructor
    · intro le
      rw [← holders_held E facts (OrderDual.ofDual A), ← holders_held E facts (OrderDual.ofDual B)]
      exact fun _ h => (holder_iff E).mpr fun ι _ X m => (holder_iff E).mp h ι X (le m)
    · intro le ι _ X m
      obtain ⟨f,k⟩ := (fixedBy_apply E _).mp m
      exact (fixedBy_apply E _).mpr ⟨f, fun g h => k g (le h)⟩

variable [Integers.Large L]

def intervalIso : IntermediateField ℚ Qbar ≃o Set.Icc Θ.field M.field :=
  InfiniteGalois.IntermediateFieldEquivClosedSubgroup.trans
    (subgroupInterval (arithmeticExtension M) (Integers.facts _ Θ.constants_le))

theorem interval_iff (F : IntermediateField ℚ Qbar) :
    (intervalIso M F).val X ↔ M.field X ∧
      ∀ g ∈ F.fixingSubgroup, M.act (Flow.inr GalQ g) X = X :=
  fixedBy_apply (arithmeticExtension M) F.fixingSubgroup

theorem interval_fixing (F : IntermediateField ℚ Qbar) (g : GalQ) :
    g ∈ F.fixingSubgroup ↔ ∀ (κ : Type) [Finite κ] (Y : L.Sub κ),
      (intervalIso M F).val Y → M.act (Flow.inr GalQ g) Y = Y := by
  let H : ClosedSubgroup GalQ := ⟨F.fixingSubgroup, InfiniteGalois.fixingSubgroup_isClosed F⟩
  change g ∈ H ↔ _
  rw [← holders_held (arithmeticExtension M) (Integers.facts _ Θ.constants_le) H]
  exact holder_iff _

end ReturnComparison.Gaussian
