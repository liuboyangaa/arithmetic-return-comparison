import Gaussian.IdelePrimary

/-! A direct transfer argument for a non-normal subgroup. -/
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

theorem power_principal (a : Cross b) (k : Killed b H) :
    Principal (b ^ H.index) := by
  classical
  let Q := Gal(F/E) ⧸ H
  let := Fintype.ofFinite Q
  let s : Q → Gal(F/E) := Quotient.out
  have e (q : Q) : (s q : Q) = q := Quotient.out_eq q
  refine ⟨∏ q, b (s q),fun σ => ?_⟩
  have r (q : Q) : b (s (σ • q)) = b σ * go σ (b (s q)) := by
    rw [← a σ (s q)]
    apply same_coset a k
    apply QuotientGroup.eq.mp
    rw [e]
    exact congrArg (fun u : Q => σ • u) (e q).symm
  have m := Equiv.prod_comp (MulAction.toPerm σ : Equiv.Perm Q) (fun q => b (s q))
  change (∏ q : Q, b (s (σ • q))) = _ at m
  simp only [r,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,← map_prod] at m
  rw [Pi.pow_apply,show H.index = Fintype.card Q from Nat.card_eq_fintype_card]
  nth_rw 1 [← m]
  rw [mul_div_cancel_right]

theorem index_principal (a : Cross b) (v : Vanish (fixedField H) F) :
    Principal (b ^ H.index) := by
  obtain ⟨c,t⟩ := restrict_kill a v
  obtain ⟨x,r⟩ := power_principal (correct_cross a c) t
  apply principal_correct (c := c ^ H.index)
  refine ⟨x,fun σ => ?_⟩
  simp only [← r,Pi.pow_apply,correct,map_pow,div_pow]

end WeilDescent
end ReturnComparison.Gaussian
