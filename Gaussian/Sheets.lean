import Gaussian.Normal

/-! The geometric action on embeddings of intermediate Gaussian fields.
The phase is taken in the ORIGINAL cover and the partial embeddings are
tested on every element of their domain. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory Function MeasureTheory
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Galois
open GaussianFoundations.Motives.GaloisCurveConstruction
open GaussianFoundations.Motives.Conductors (Matches)

variable {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L}
  {Z : Flow} {N : Cover Θ Z} {γ : Z →ₜ* GalQ}
  {M : Cover Θ (.prod GalQ)} {F D : IntermediateField ℚ Qbar}

def toFullField (F : IntermediateField ℚ Qbar) :
    (F →ₐ[ℚ] Qbar) ≃ (F →ₐ[ℚ] (⊤ : IntermediateField ℚ Qbar)) where
  toFun f := f.codRestrict (⊤ : IntermediateField ℚ Qbar).toSubalgebra fun _ => trivial
  invFun g := (⊤ : IntermediateField ℚ Qbar).val.comp g
  left_inv _ := AlgHom.ext fun _ => rfl
  right_inv _ := AlgHom.ext fun _ => Subtype.ext rfl

abbrev Sheet (M : Cover Θ (.prod GalQ)) (F : IntermediateField ℚ Qbar) :=
  LayerHom M F ⊤

def sheetEquiv (M : Cover Θ (.prod GalQ)) (F : IntermediateField ℚ Qbar) :
    (F →ₐ[ℚ] Qbar) ≃ Sheet M F :=
  (toFullField F).trans (arrowEquiv M F ⊤)

theorem full_target (M : Cover Θ (.prod GalQ)) : layer M ⊤ = M.field := by
  have e : intervalIso M ⊤ = ⟨M.field,M.le,le_rfl⟩ := by
    apply le_antisymm
    · exact (intervalIso M ⊤).property.2
    · obtain ⟨F, h⟩ := (intervalIso M).surjective ⟨M.field,M.le,le_rfl⟩
      rw [← h]
      exact (intervalIso M).monotone le_top
  exact congrArg Subtype.val e

theorem restrict_sheet (M : Cover Θ (.prod GalQ)) (f : D →ₐ[ℚ] Qbar) (i : F →ₐ[ℚ] D) :
    sheetEquiv M F (f.comp i) = arrowComp (sheetEquiv M D f) (arrowEquiv M F D i) :=
  compare_comp M i (toFullField D f)

def ActsOn (N : Cover Θ Z) (z : Z) (A B : Sheet M F) : Prop :=
  ∀ (ι : Type) [Finite ι] (X : Elem (layer M F) ι),
    (B.app X).val = N.act (Z.phase z)⁻¹ (A.app X).val

variable {k : CoversGal N γ}

theorem on_element (r : Restricts N M (coverQuotient k)) (z : Z)
    {ι : Type} [Finite ι] {X : L.Sub ι} (m : M.field X) :
    N.act (Z.phase z)⁻¹ X = travel M (γ z) X := by
  rw [← r.act m]
  have e : coverQuotient k (Z.phase z)⁻¹ = Flow.inr GalQ (γ z)⁻¹ := by
    apply Flow.prod_ext
    · rw [Motives.Onto.pos_hom]
      simp
    · rw [Flow.snd_inr]
      change γ (Z.phase z)⁻¹ = _
      simp [Flow.phase_apply]
  rw [e]
  rfl

theorem sheet_action (r : Restricts N M (coverQuotient k)) (z : Z)
    (f : F →ₐ[ℚ] Qbar) {ι : Type} [Finite ι] (X : Elem (layer M F) ι) :
    ((sheetEquiv M F ((γ z).toAlgHom.comp f)).app X).val =
      N.act (Z.phase z)⁻¹ ((sheetEquiv M F f).app X).val := by
  obtain ⟨g, e⟩ := extends_scalar (toFullField F f)
  have c (y : F) : (toFullField F ((γ z).toAlgHom.comp f) y).val = (γ z * g) y :=
    congrArg (γ z) (e y)
  have m := (intervalIso M F).property.2 X.property
  rw [on_element r z ((intervalIso M ⊤).property.2 ((sheetEquiv M F f).app X).property)]
  exact (arrow_spec M _ c X).trans ((travel_mul M _ _ m).trans
    (congrArg (travel M (γ z) ·) (arrow_spec M _ e X).symm))

theorem sheet_action_iff (r : Restricts N M (coverQuotient k)) (z : Z)
    (f g : F →ₐ[ℚ] Qbar) :
    ActsOn N z (sheetEquiv M F f) (sheetEquiv M F g) ↔
      g = (γ z).toAlgHom.comp f := by
  constructor
  · intro a
    exact (sheetEquiv M F).injective (arrow_ext fun ι _ X =>
      (a ι X).trans (sheet_action r z f X).symm)
  · rintro rfl ι _ X
    exact sheet_action r z f X

end ReturnComparison.Gaussian
