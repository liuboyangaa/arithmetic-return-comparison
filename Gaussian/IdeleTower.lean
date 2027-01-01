import Gaussian.IdeleRestriction

/-! Inflation from a quotient is established by descent of the
individual idèle classes. No choice of section is required to be multiplicative. -/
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

variable [H.Normal] [IsGalois E F]

omit [IsGalois E F] in
theorem go_inc (L : IntermediateField E F) [Normal E L] (σ : Gal(F/E)) (c : Class L) :
    inc (algebraMap L F) (go (AlgEquiv.restrictNormalHom L σ) c) =
    go σ (inc (algebraMap L F) c) := by
  unfold go
  rw [← inc_comp,← inc_comp]
  exact congrArg (fun f : L →+* F => inc f c)
    (RingHom.ext (σ.restrictNormal_commutes L))

theorem factor_cross (a : Cross b) (k : Killed b H) :
    ∃ d : Gal(fixedField H/E) → Class (fixedField H),
      ∀ σ, inc (algebraMap (fixedField H) F) (d (AlgEquiv.restrictNormalHom
        (fixedField H) σ)) = b σ := by
  let L := fixedField H
  let r : Gal(F/E) →* Gal(L/E) := AlgEquiv.restrictNormalHom L
  choose s e using (show Surjective r from AlgEquiv.restrictNormalHom_surjective F)
  choose y d using downstairs a k
  refine ⟨fun τ => y (s τ),fun σ => ?_⟩
  refine (d (s (r σ))).trans (same_coset a k ?_)
  have j : r.ker = H := (restrictNormalHom_ker L).trans (fixingSubgroup_fixedField H)
  rw [← j,MonoidHom.mem_ker,map_mul,map_inv,e,inv_mul_cancel]

theorem tower_vanish (u : Vanish (fixedField H) F) (v : Vanish E (fixedField H)) :
    Vanish E F := by
  intro c m
  obtain ⟨x,k⟩ := restrict_kill m u
  apply principal_correct (c := x)
  obtain ⟨d,z⟩ := factor_cross (correct_cross m x) k
  have a : Cross d := by
    intro σ τ
    obtain ⟨s,rfl⟩ := AlgEquiv.restrictNormalHom_surjective F σ
    obtain ⟨t,rfl⟩ := AlgEquiv.restrictNormalHom_surjective F τ
    apply inc_inj (F := F)
    rw [← map_mul,z,map_mul,z,go_inc,z,correct_cross m x _ _]
  obtain ⟨y,p⟩ := v d a
  refine ⟨inc (algebraMap (fixedField H) F) y,fun σ => ?_⟩
  rw [← z,p,map_div,go_inc]

end WeilDescent
end ReturnComparison.Gaussian
