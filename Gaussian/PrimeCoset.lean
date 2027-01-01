import Gaussian.CyclicCharacters

/-! An arbitrary field and one prime-order automorphism. Pass
to the fixed field of that automorphism, not a normal closure over Q. -/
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
open scoped Classical

open IntermediateField
variable {p : ℕ} {σ : Gal(F/ℚ)}

theorem prime_coset (h : W.IsWeil) (b : p.Prime)
    (a : W.act w i = i.comp σ.toRingEquiv.toRingHom)
    (j : w ∉ W.sub i) (l : w ^ p ∈ W.sub i)
    (χ : Class F →ₜ* Circle) (e : ∀ v ∈ W.sub i,
      χ (W.artin i ((w*v)^p)) = 1) :
    ∃ ψ : Class F →ₜ* Circle, ∀ u ∈ W.sub i,
      χ (W.artin i u) = ψ (W.artin i (w⁻¹*u*w)) / ψ (W.artin i u) := by
  let H := Subgroup.zpowers σ
  let E := fixedField H
  have : IsGalois E F := IsGalois.of_fixed_field F H
  let y : H := ⟨σ,Subgroup.mem_zpowers σ⟩
  let τ : Gal(F/E) := subgroupEquivAlgEquiv H y
  have d : W.act w i = i.comp τ.toRingEquiv.toRingHom := a
  have g (r : Gal(F/E)) : r ∈ Submonoid.powers τ := by
    obtain ⟨x,rfl⟩ := (subgroupEquivAlgEquiv H).surjective r
    obtain ⟨n,m⟩ := mem_powers_iff_mem_zpowers.mpr (show x.1 ∈ Subgroup.zpowers σ from x.2)
    exact ⟨n,(map_pow (subgroupEquivAlgEquiv H) y n).symm.trans
      (congrArg _ (show y^n = x from Subtype.ext m))⟩
  have := Fact.mk b
  have k : orderOf τ = p := by
    apply orderOf_eq_prime
    · apply comp_inj i
      exact (act_pow d p).symm.trans (sub_act.mp l)
    · intro m
      rw [m] at d
      exact j (sub_act.mpr d)
  obtain ⟨ψ,s⟩ := coset_coboundary h g d χ (by rw [k];exact e)
  refine ⟨ψ,fun u q => ?_⟩
  have r := coordinate_change h _ (τ⁻¹).surjective (act_inverse d) q
  rw [inv_inv] at r
  rw [r]
  exact s _

end WeilDescent

end ReturnComparison.Gaussian
