import Gaussian.IdeleFixed

/-! Galois-fixed idèle classes descend. The only cohomology
input here is field Hilbert 90 from mathlib. -/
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

theorem diag_injective : Injective (diag : Fˣ → Idele F) :=
  fun _ _ h => Units.ext (AdeleRing.algebraMap_injective (𝓞 F) F (congrArg Units.val h))

variable [Algebra E F]

omit [NumberField E] in
theorem diag_conj (σ : Gal(F/E)) (a : Fˣ) :
    diag (σ • a) = push (σ : F →+* F) (diag a) :=
  Units.ext (adeleMap_algebraMap₆ (σ : F →+* F) a).symm

theorem class_fixed [IsGalois E F] {c : Class F}
    (h : ∀ σ : Gal(F/E), inc (σ : F →+* F) c = c) :
    ∃ b : Class E, inc (algebraMap E F) b = c := by
  let : Module.Finite E F := Module.Finite.of_restrictScalars_finite ℚ E F
  obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective c
  have obs (σ : Gal(F/E)) : ∃ a : Fˣ, diag a = push (σ : F →+* F) u / u := by
    change push (σ : F →+* F) u / u ∈ IdeleGroup.principalSubgroup (𝓞 F) F
    apply (QuotientGroup.eq_one_iff _).mp
    rw [QuotientGroup.mk_div,← inc_mk,h,div_self']
  choose a d using obs
  have eq : groupCohomology.IsMulCocycle₁ a := by
    intro σ τ
    apply diag_injective
    rw [map_mul,diag_conj,d,d,d,map_div]
    have m : push ((σ * τ : Gal(F/E)) : F →+* F) u =
        push (σ : F →+* F) (push (τ : F →+* F) u) :=
      Units.ext (adeleMap_comp₂ (τ : F →+* F) (σ : F →+* F) _)
    rw [m]
    exact (div_mul_div_cancel ..).symm
  obtain ⟨y,r⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units a eq
  have fixed (σ : Gal(F/E)) : push (σ : F →+* F) (u / diag y) = u / diag y := by
    have k := d σ
    rw [← r,map_div,diag_conj] at k
    rw [map_div,div_eq_div_iff_mul_eq_mul]
    exact (div_eq_div_iff_mul_eq_mul.mp k).symm.trans (mul_comm ..)
  obtain ⟨v,z⟩ := idele_descend fixed
  refine ⟨v,?_⟩
  rw [inc_mk,z,QuotientGroup.mk_div,
    (QuotientGroup.eq_one_iff _).mpr (show diag y ∈ IdeleGroup.principalSubgroup (𝓞 F) F from
      ⟨y,rfl⟩),div_one]

end WeilDescent
end ReturnComparison.Gaussian
