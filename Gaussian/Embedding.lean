import Gaussian.Transport

/-! All embeddings over the base. The objects are identified by the
order isomorphism, and the arrows by a bijection preserving identities
and composition. Neither side is restricted to Galois extensions. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Galois

variable {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L}
  (M : Cover Θ (.prod GalQ))
  {F D T : IntermediateField ℚ Qbar}

abbrev LayerHom (F D : IntermediateField ℚ Qbar) :=
  FieldArrow Θ.field (layer M F) (layer M D)

def Corresponds (f : F →ₐ[ℚ] D) (u : LayerHom M F D) : Prop :=
  ∃ g : GalQ, (∀ x : F, (f x).val = g x) ∧
    ∀ (ι : Type) [Finite ι] (X : Elem (layer M F) ι), (u.app X).val = travel M g X.val

theorem to_gaussian (f : F →ₐ[ℚ] D) : ∃ u : LayerHom M F D, Corresponds M f u := by
  obtain ⟨g, e⟩ := extends_scalar f
  have into := (travel_into M F D g).mp fun x => (e x) ▸ (f x).property
  let σ : PartialFieldEmb (layer M F) L := (travel M g).restrict (intervalIso M F).property.2
  let u : LayerHom M F D :=
    { app := fun {ι} _ X => ⟨travel M g X.val, into ι X⟩
      isEmb := ⟨σ, fun _ _ _ => rfl⟩
      base_eq := fun _ _ _ h => ((arithmeticExtension M).fixed_iff.mp h).2 _ }
  exact ⟨u, g, e, fun _ _ _ => rfl⟩

theorem from_gaussian (u : LayerHom M F D) : ∃ f : F →ₐ[ℚ] D, Corresponds M f u := by
  obtain ⟨g, e⟩ := extends_arrow M u
  have into := (travel_into M F D g).mpr fun ι _ X => (e ι X) ▸ (u.app X).property
  let f : F →ₐ[ℚ] D := (g.toAlgHom.comp F.val).codRestrict D.toSubalgebra into
  exact ⟨f, g, fun _ => rfl, e⟩

theorem comparison_injective {f f' : F →ₐ[ℚ] D} {u u' : LayerHom M F D}
    (h : Corresponds M f u) (h' : Corresponds M f' u') : f = f' ↔ u = u' := by
  obtain ⟨a, e, t⟩ := h
  obtain ⟨b, e', t'⟩ := h'
  constructor
  · rintro rfl
    exact arrow_ext fun ι _ X =>
      (t ι X).trans (((travel_eq M F a b).mp
        (fun y => (e y).symm.trans (e' y)) ι X).trans (t' ι X).symm)
  · rintro rfl
    apply AlgHom.ext
    intro x
    exact Subtype.ext ((e x).trans (((travel_eq M F a b).mpr
      (fun ι _ X => (t ι X).symm.trans (t' ι X)) x).trans (e' x).symm))

def arrowEquiv (F D : IntermediateField ℚ Qbar) : (F →ₐ[ℚ] D) ≃ LayerHom M F D where
  toFun f := (to_gaussian M f).choose
  invFun u := (from_gaussian M u).choose
  left_inv f := (comparison_injective M (from_gaussian M _).choose_spec
    (to_gaussian M f).choose_spec).mpr rfl
  right_inv u := (comparison_injective M (to_gaussian M _).choose_spec
    (from_gaussian M u).choose_spec).mp rfl

theorem arrow_spec (f : F →ₐ[ℚ] D) {g : GalQ} (e : ∀ x : F, (f x).val = g x)
    {ι : Type} [Finite ι] (X : Elem (layer M F) ι) :
    ((arrowEquiv M F D f).app X).val = travel M g X.val := by
  obtain ⟨b, eq, h⟩ := (to_gaussian M f).choose_spec
  exact (h ι X).trans ((travel_eq M F b g).mp (fun x => (eq x).symm.trans (e x)) ι X)

theorem compare_id (F : IntermediateField ℚ Qbar) :
    arrowEquiv M F F (AlgHom.id ℚ F) = arrowId _ _ := by
  apply arrow_ext
  intro ι _ X
  rw [arrow_spec M _ (g := 1) (fun _ => rfl), travel_one M ((intervalIso M F).property.2 X.property)]
  rfl

theorem compare_comp (f : F →ₐ[ℚ] D) (g : D →ₐ[ℚ] T) :
    arrowEquiv M F T (g.comp f) = arrowComp (arrowEquiv M D T g) (arrowEquiv M F D f) := by
  obtain ⟨a, e⟩ := extends_scalar f
  obtain ⟨b, h⟩ := extends_scalar g
  have k (x : F) : (g.comp f x).val = (b * a) x := (h (f x)).trans (congrArg b (e x))
  apply arrow_ext
  intro ι _ X
  change _ = ((arrowEquiv M D T g).app ((arrowEquiv M F D f).app X)).val
  rw [arrow_spec M _ k, arrow_spec M _ h, arrow_spec M _ e,
    travel_mul M _ _ ((intervalIso M F).property.2 X.property)]

end ReturnComparison.Gaussian
