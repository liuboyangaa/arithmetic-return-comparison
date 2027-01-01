import Gaussian.Finite

/-! Gaussian normality and the actual group action on a normal layer.
This applies to infinite closed normal subgroups as well as open ones. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory Set Function Topology
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Galois

variable {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L}
  (M : Cover Θ (.prod GalQ)) {F D : IntermediateField ℚ Qbar}

theorem normal_layer (F : IntermediateField ℚ Qbar) [F.fixingSubgroup.Normal] :
    ∃ E : GalExt Θ.field (layer M F) (GalQ ⧸ F.fixingSubgroup),
      ∀ (ι : Type) [Finite ι] (X : L.Sub ι), layer M F X →
        ∀ g : GalQ, E (QuotientGroup.mk g) X = M.act (Flow.inr GalQ g) X := by
  have : IsClosed (F.fixingSubgroup : Set GalQ) := InfiniteGalois.fixingSubgroup_isClosed F
  obtain ⟨A, E, e, eq⟩ := (Integers.facts (arithmeticExtension M) Θ.constants_le).quotient
    (QuotientGroup.mk' F.fixingSubgroup) QuotientGroup.continuous_mk QuotientGroup.mk_surjective
  have h : A = layer M F := by
    refine SubField.ext fun ι _ X => e.trans ?_
    rw [layer,interval_iff]
    exact and_congr_right fun _ => forall_congr' fun g =>
      imp_congr (QuotientGroup.eq_one_iff g) Iff.rfl
  subst A
  exact ⟨E,fun _ _ _ m g => eq g m⟩

theorem layer_invariant (n : IsGaloisExt Θ.field (layer M F)) (g : GalQ) :
    ∀ x : F, g x ∈ F := by
  obtain ⟨G, _, _, _, _, _, ⟨E⟩⟩ := n
  let σ := (travel M g).restrict (intervalIso M F).property.2
  obtain ⟨b, e⟩ := E.conjugate ((SitedFieldEmbedding.id L).toPartialFieldEmb _) σ
    (fun _ _ _ h => ((arithmeticExtension M).fixed_iff.mp h).2 _)
  apply (travel_into M F F g).mpr
  intro ι _ X
  have a : travel M g X.val = E b X.val := e X.property
  rw [a]
  exact E.mem _ X.property

theorem normal_iff (F : IntermediateField ℚ Qbar) :
    IsGaloisExt Θ.field (layer M F) ↔ IsGalois ℚ F := by
  rw [← InfiniteGalois.normal_iff_isGalois]
  constructor
  · intro n
    constructor
    intro g h a x
    let y : F := ⟨a.symm x, layer_invariant M n a⁻¹ x⟩
    have e : g (a.symm x) = a.symm x := h y
    change a (g (a.symm x)) = x
    rw [e,AlgEquiv.apply_symm_apply]
  · intro h
    have : IsClosed (F.fixingSubgroup : Set GalQ) := InfiniteGalois.fixingSubgroup_isClosed F
    obtain ⟨E,_⟩ := normal_layer M F
    exact ⟨_, _, _, inferInstance, inferInstance, inferInstance, ⟨E⟩⟩

end ReturnComparison.Gaussian
