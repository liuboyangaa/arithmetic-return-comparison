import Gaussian.IdeleVanish

/-! Restriction of a Weil action to a finite Galois subfield. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open NumberField Filter Topology Function GaussianFoundations.Ideles
open SteinbergRankThree (adeleMap₃ adeleMap_comp₂ continuous_adeleMap₄ adeleMap_algebraMap₆)
open Maass.Legs.ReciprocityClassField.ClassField (both ext_both adeleMap_both₂ both_self
  exists_classMap arch_adeleMap₃ ev_adeleMap_eq_one_iff)
open GeneralLinearForms.MainStatements₂.Weil2
open GaussianFoundations.Motives (Qbar GalQ)
variable {E F K : Type} [Field E] [NumberField E] [Field F] [NumberField F]
    [Field K] [NumberField K] {W : Candidate}

variable {i : F →+* Qbar} {u v w : W.W}

variable {Z : Type} [Group Z] {α β : Z →* W.W}
variable [IsGalois ℚ F]

theorem over_rat (W : Candidate) (w : W.W) (i : ℚ →+* Qbar) : w ∈ W.sub i :=
  sub_act.mpr (Subsingleton.elim ..)

def restrict (W : Candidate) (i : F →+* Qbar) : W.W →* Gal(F/ℚ) :=
  let d (w : W.W) := over_open (E := ℚ) (i := i) (over_rat W w _)
  MonoidHom.mk' (fun w => (d w).choose) fun v w =>
    comp_inj i ((d (v*w)).choose_spec.symm.trans
      (act_times (d v).choose_spec (d w).choose_spec))

theorem act_restrict (W : Candidate) (w : W.W) (i : F →+* Qbar) :
    W.act w i = i.comp (restrict W i w).toRingEquiv.toRingHom :=
  (over_open (E := ℚ) (i := i) (over_rat W w _)).choose_spec

theorem sub_restrict : w ∈ W.sub i ↔ restrict W i w = 1 := by
  rw [sub_act,act_restrict]
  exact ⟨fun h => comp_inj i (show i.comp _ = i from h),fun h => by rw [h];rfl⟩

end WeilDescent
end ReturnComparison.Gaussian
