import Gaussian.WeilTransfer

/-! Identify a subfield stabilizer modulo the upper stabilizer with
the ordinary finite Galois group, independently of representatives. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open NumberField Filter Topology Function GaussianFoundations.Ideles
open SteinbergRankThree (adeleMap₃ adeleMap_comp₂ continuous_adeleMap₄ adeleMap_algebraMap₆)
open Maass.Legs.ReciprocityClassField.ClassField (both ext_both adeleMap_both₂ both_self
  exists_classMap arch_adeleMap₃ ev_adeleMap_eq_one_iff)
open GeneralLinearForms.MainStatements₂.Weil2
open GaussianFoundations.Motives (Qbar GalQ)
variable {E F K : Type} [Field E] [Field F]
    [Field K] [NumberField K] {W : Candidate}

variable {i : F →+* Qbar} {u v w : W.W}

variable [Algebra E F]
theorem same_over [IsGalois E F] {j : F →+* Qbar}
    (h : j.comp (algebraMap E F) = i.comp (algebraMap E F)) :
    ∃ σ : Gal(F/E), i.comp σ.toRingEquiv.toRingHom = j := by
  let := i.toAlgebra
  let := (i.comp (algebraMap E F)).toAlgebra
  have : IsScalarTower E F Qbar := .of_algebraMap_eq' rfl
  let k : F →ₐ[E] Qbar := ⟨j,RingHom.congr_fun h⟩
  exact ⟨k.restrictNormal' F,RingHom.ext (k.restrictNormal_commutes F)⟩

theorem comp_inj (i : F →+* Qbar) :
    Injective (fun σ : Gal(F/E) => i.comp σ.toRingEquiv.toRingHom) := by
  intro σ τ e
  exact AlgEquiv.ext fun x => i.injective (RingHom.congr_fun e x)

theorem act_inverse {σ : Gal(F/E)} (a : W.act w i = i.comp σ.toRingEquiv.toRingHom) :
    W.act w⁻¹ i = i.comp (σ⁻¹).toRingEquiv.toRingHom := by
  have r : W.act w (i.comp (σ⁻¹).toRingEquiv.toRingHom) = i := by
    rw [act_comp,a]
    exact RingHom.ext fun x => congrArg i (σ.apply_symm_apply x)
  rw [← r,← act_mul,inv_mul_cancel,act_one,r]

theorem act_times {σ τ : Gal(F/E)} (a : W.act w i = i.comp σ.toRingEquiv.toRingHom)
    (b : W.act u i = i.comp τ.toRingEquiv.toRingHom) :
    W.act (w*u) i = i.comp (σ * τ).toRingEquiv.toRingHom := by
  rw [act_mul,b,act_comp,a]
  rfl

theorem over_open [IsGalois E F] (h : w ∈ W.sub (i.comp (algebraMap E F))) :
    ∃ σ : Gal(F/E), W.act w i = i.comp σ.toRingEquiv.toRingHom := by
  obtain ⟨σ,e⟩ := same_over (E := E) (i := i) (j := W.act w i) (sub_act.mp h)
  exact ⟨σ,e.symm⟩

end WeilDescent
end ReturnComparison.Gaussian
