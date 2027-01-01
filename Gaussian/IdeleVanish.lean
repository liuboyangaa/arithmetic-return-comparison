import Gaussian.IdeleIndex

/-! Triviality of all idèle class 1-cocycles over arbitrary finite
Galois extensions of number fields, under existence of a Weil candidate. -/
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

def differences (E F : Type) [Field E] [Field F] [NumberField F] [Algebra E F] :
    Class F →* (Gal(F/E) → Class F) :=
  MonoidHom.mk' (fun c σ => c / go σ c) fun c d => by
    funext σ
    rw [Pi.mul_apply,map_mul,mul_div_mul_comm]

omit [NumberField E] in
theorem principal_iff : Principal b ↔ b ∈ (differences E F).range := by
  constructor
  · rintro ⟨c,m⟩
    exact ⟨c,funext fun σ => (m σ).symm⟩
  · rintro ⟨c,rfl⟩
    exact ⟨c,fun _ => rfl⟩

theorem vanish [IsGalois E F] (h : W.IsWeil) : Vanish E F := by
  intro c a
  let q := QuotientGroup.mk' (differences E F).range
  suffices m : orderOf (q c) = 1 from principal_iff.mpr
    ((QuotientGroup.eq_one_iff _).mp (orderOf_eq_one_iff.mp m))
  by_contra n
  obtain ⟨p,g,r⟩ := Nat.exists_prime_and_dvd n
  let : Fact p.Prime := ⟨g⟩
  let S : Sylow p Gal(F/E) := Classical.arbitrary _
  let U : Subgroup Gal(F/E) := S
  have k : IsPGroup p Gal(F/fixedField U) :=
    S.isPGroup'.of_equiv (subgroupEquivAlgEquiv U)
  have t := principal_iff.mp (index_principal (H := U) a (p_vanish h k))
  have e : q c ^ U.index = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr t
  exact S.not_dvd_index (r.trans (orderOf_dvd_of_pow_eq_one e))

end WeilDescent
end ReturnComparison.Gaussian
