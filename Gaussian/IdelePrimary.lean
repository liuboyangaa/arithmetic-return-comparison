import Gaussian.IdeleTower

/-! Induction by a central cyclic subgroup. -/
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

variable [IsGalois E F] {p : ℕ} [Fact p.Prime]

theorem smaller [H.Normal] (n : H ≠ ⊥) :
    Nat.card Gal(fixedField H/E) < Nat.card Gal(F/E) := by
  rw [← Nat.card_congr (IsGalois.normalAutEquivQuotient H).toEquiv]
  change H.index < _
  have b := H.one_lt_card_iff_ne_bot.mpr n
  exact (lt_mul_of_one_lt_right (show 0 < H.index from Finite.card_pos (α := Gal(F/E) ⧸ H)) b).trans_eq H.index_mul_card

omit [IsGalois E F] in
theorem central_step [Nontrivial Gal(F/E)] (a : IsPGroup p Gal(F/E)) :
    ∃ H : Subgroup Gal(F/E), H.Normal ∧ IsCyclic H ∧ H ≠ ⊥ := by
  let := a.center_nontrivial
  obtain ⟨x,r⟩ := exists_ne (1 : Subgroup.center Gal(F/E))
  refine ⟨Subgroup.zpowers x.val,Subgroup.normal_of_le_center
    (Subgroup.zpowers_le.mpr x.property),inferInstance,?_⟩
  intro e
  have t := Subgroup.mem_zpowers x.val
  rw [e,Subgroup.mem_bot] at t
  exact r (Subtype.ext t)

theorem p_vanish (h : W.IsWeil) (a : IsPGroup p Gal(F/E)) :
    Vanish E F := by
  induction r : Nat.card Gal(F/E) using Nat.strong_induction_on generalizing F with
  | h n ih =>
    cases subsingleton_or_nontrivial Gal(F/E) with
    | inl s =>
      intro b u
      exact ⟨1,fun σ => by rw [Subsingleton.elim σ 1,cross_one u,map_one,div_one]⟩
    | inr s =>
      obtain ⟨H,m,j,t⟩ := central_step a
      have c := (subgroupEquivAlgEquiv H).isCyclic.mp j
      apply tower_vanish (H := H) (cyclic_vanish h)
      exact ih _ ((smaller t).trans_eq r) (a.of_surjective _ (AlgEquiv.restrictNormalHom_surjective F)) rfl

end WeilDescent
end ReturnComparison.Gaussian
