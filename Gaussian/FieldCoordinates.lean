import Gaussian.ReferenceGroup

/-! Restrict a compact splitting to the actual field subgroup. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GeneralLinearForms.Unique (Cpt Der Hilbert pre IsOpenNormal)
open GaussianFoundations
open GaussianFoundations.Motives (GalQ)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open LocalLanglandsTheory NumberField Function
open Parameters Realization OpenGroups
variable {W : Candidate} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
    {D D' : LocalLanglandsTheory.Datum} {A B : Cpt}
    (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
    {φ : D.Z →ₜ* W.W} {φ' : D'.Z →ₜ* W.W}

open GaussianFoundations.Zeros (URep)
open scoped Classical

theorem slice_open (i : K →+* Qb) : IsOpen (pre T.γ (fixing i) : Set B) :=
  (fixing_open i).preimage T.γ.continuous

abbrev slice (i : K →+* Qb) : Cpt :=
  B.sub (pre T.γ (fixing i)) (Subgroup.isClosed_of_isOpen _ (slice_open T i))

theorem at_slice (i : K →+* Qb) (z : D'.Z) :
    (T.f z).2 ∈ pre T.γ (fixing i) ↔ z ∈ fieldGroup D' i := by
  change T.γ (T.f z).2 ∈ fixing i ↔ _
  rw [T.gal,at_field]
  rfl

def fieldCoordinates (i : K →+* Qb) :
    fieldGroup D' i ≃ₜ* Time × slice T i :=
  ContinuousMulEquiv.mk' (Homeomorph.mk
    { toFun := fun z => ((T.f z).1, ⟨(T.f z).2,(at_slice T i z).mpr z.2⟩)
      invFun := fun y => ⟨T.f.symm (y.1,y.2.1), (at_slice T i _).mp
        (by rw [T.f.apply_symm_apply];exact y.2.2)⟩
      left_inv := fun z => Subtype.ext (T.f.symm_apply_apply _)
      right_inv := fun y => by
        apply Prod.ext
        · change (T.f (T.f.symm (y.1,y.2.1))).1 = y.1
          rw [T.f.apply_symm_apply]
        · apply Subtype.ext
          change (T.f (T.f.symm (y.1,y.2.1))).2 = y.2.1
          rw [T.f.apply_symm_apply] }
    (by exact ((T.f.continuous.comp continuous_subtype_val).fst.prodMk
      ((T.f.continuous.comp continuous_subtype_val).snd.subtype_mk _)))
    (by exact (T.f.symm.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _))
    (fun x y => Prod.ext (congrArg (fun p : Time × B => p.1) (map_mul T.f x.1 y.1))
      (Subtype.ext (congrArg (fun p : Time × B => p.2) (map_mul T.f x.1 y.1))))

def atCompact (i : K →+* Qb) : fieldGroup D' i →ₜ* slice T i :=
  (ContinuousMonoidHom.snd _ _).comp (fieldCoordinates T i : fieldGroup D' i →ₜ* Time × slice T i)

theorem atCompact_val (z : fieldGroup D' i) : (atCompact T i z).1 = (T.f z).2 := rfl

end WeilDescent

end ReturnComparison.Gaussian
