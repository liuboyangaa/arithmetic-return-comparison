import Gaussian.CyclicVanish

/-! Restriction, normalization on a subgroup, and invariance of
the remaining values for a normal subgroup. -/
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

variable [Algebra E F]

open IntermediateField
variable {b : Gal(F/E) → Class F} {H : Subgroup Gal(F/E)}

def Killed (b : Gal(F/E) → Class F) (H : Subgroup Gal(F/E)) :=
  ∀ σ ∈ H, b σ = 1

theorem restrict_kill (a : Cross b) (v : Vanish (fixedField H) F) :
    ∃ c, Killed (correct b c) H := by
  let b' := fun σ : Gal(F/fixedField H) => b (σ.restrictScalars E)
  have m : Cross b' := fun σ τ => a (σ.restrictScalars E) (τ.restrictScalars E)
  obtain ⟨c,e⟩ := v b' m
  refine ⟨c,fun σ p => ?_⟩
  have t : b σ = c / go σ c := e (subgroupEquivAlgEquiv H ⟨σ,p⟩)
  rw [correct,t,div_self']

omit [NumberField E] in
theorem same_coset (a : Cross b) (k : Killed b H) {σ τ : Gal(F/E)}
    (e : σ⁻¹ * τ ∈ H) : b σ = b τ := by
  have r := a σ (σ⁻¹ * τ)
  rw [mul_inv_cancel_left,k _ e,map_one,mul_one] at r
  exact r.symm

omit [NumberField E] in
theorem value_fixed [H.Normal] (a : Cross b) (k : Killed b H) (σ : Gal(F/E))
    {τ : Gal(F/E)} (m : τ ∈ H) : go τ (b σ) = b σ := by
  have r := a τ σ
  rw [k _ m,one_mul] at r
  exact r.symm.trans (same_coset a k (σ := σ) (τ := τ*σ)
    (by rw [← mul_assoc];exact Subgroup.Normal.conj_mem' inferInstance τ m σ)).symm

theorem downstairs [H.Normal] [IsGalois E F] (a : Cross b) (k : Killed b H) (σ : Gal(F/E)) :
    ∃ y : Class (fixedField H), inc (algebraMap (fixedField H) F) y = b σ := by
  apply class_fixed
  intro τ
  obtain ⟨t,rfl⟩ := (subgroupEquivAlgEquiv H).surjective τ
  exact value_fixed a k σ t.property

end WeilDescent
end ReturnComparison.Gaussian
