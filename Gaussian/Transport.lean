import Gaussian.Arrows

/-! Explicit comparison of stabilizers, transporter sets and equality
of restrictions. There is no normality assumption on either field. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Galois

variable {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L}
  (M : Cover Θ (.prod GalQ))
  {ι : Type} [Finite ι] {X : L.Sub ι}
  {F D : IntermediateField ℚ Qbar}

theorem layer_mem : layer M F X ↔ M.field X ∧
    ∀ g ∈ F.fixingSubgroup, travel M g X = X := by
  rw [layer,interval_iff]
  exact and_congr_right fun _ => ⟨fun h g m => h _ (inv_mem m), fun h g m => by
    have e := h g⁻¹ (inv_mem m)
    unfold travel at e
    rw [inv_inv] at e
    exact e⟩

theorem layer_fixing (F : IntermediateField ℚ Qbar) (g : GalQ) :
    g ∈ F.fixingSubgroup ↔ ∀ (κ : Type) [Finite κ] (Y : Elem (layer M F) κ),
      travel M g Y.val = Y.val := by
  rw [← F.fixingSubgroup.inv_mem_iff, interval_fixing M]
  exact ⟨fun h ι _ Y => h ι _ Y.property, fun h ι _ Y m => h ι ⟨Y,m⟩⟩

theorem travel_eq (F : IntermediateField ℚ Qbar) (a b : GalQ) :
    (∀ x : F, a x = b x) ↔ ∀ (κ : Type) [Finite κ] (Y : Elem (layer M F) κ),
      travel M a Y.val = travel M b Y.val := by
  have c : (∀ x : F, a x = b x) ↔ b⁻¹ * a ∈ F.fixingSubgroup := by
    constructor
    · intro h x
      change b.symm (a x) = x
      rw [h, AlgEquiv.symm_apply_apply]
    · intro h x
      simpa using congrArg b (show b.symm (a x) = x from h x)
  rw [c, layer_fixing M]
  constructor
  · intro h κ _ Y
    have m := (intervalIso M F).property.2 Y.property
    have e := travel_mul M b (b⁻¹ * a) m
    rw [mul_inv_cancel_left, h] at e
    exact e
  · intro h κ _ Y
    have m := (intervalIso M F).property.2 Y.property
    rw [travel_mul M _ _ m, h, ← travel_mul M _ _ m, inv_mul_cancel, travel_one M m]

theorem scalar_mem {x : Qbar} : x ∈ D ↔ ∀ g ∈ D.fixingSubgroup, g x = x := by
  have e : x ∈ IntermediateField.fixedField D.fixingSubgroup ↔ x ∈ D := by
    rw [InfiniteGalois.fixedField_fixingSubgroup D]
  rw [← e, IntermediateField.mem_fixedField_iff]

theorem travel_into (F D : IntermediateField ℚ Qbar) (g : GalQ) :
    (∀ x : F, g x ∈ D) ↔ ∀ (κ : Type) [Finite κ] (Y : Elem (layer M F) κ),
      layer M D (travel M g Y.val) := by
  constructor
  · intro h κ _ Y
    have m := (intervalIso M F).property.2 Y.property
    refine (layer_mem M).mpr ⟨travel_mem M g m, fun a ha => ?_⟩
    rw [← travel_mul M _ _ m]
    exact (travel_eq M F (a * g) g).mp (fun x => scalar_mem.mp (h x) a ha) κ Y
  · intro h x
    apply scalar_mem.mpr
    intro a ha
    apply (travel_eq M F (a * g) g).mpr _ x
    intro κ _ Y
    rw [travel_mul M _ _ ((intervalIso M F).property.2 Y.property)]
    exact ((layer_mem M).mp (h κ Y)).2 a ha

theorem extends_scalar (f : F →ₐ[ℚ] D) : ∃ g : GalQ, ∀ x : F, (f x).val = g x :=
  ⟨AlgEquiv.ofBijective (f.liftNormal Qbar) (AlgHom.normal_bijective ℚ Qbar Qbar _),
    fun x => (f.liftNormal_commutes Qbar x).symm⟩

end ReturnComparison.Gaussian
