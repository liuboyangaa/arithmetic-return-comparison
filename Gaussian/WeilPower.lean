import Gaussian.WeilAbelian

/-! Reduction of a stabilizer with cyclic Galois quotient to one lift. -/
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


variable [Algebra E F] {τ : Gal(F/E)}

theorem act_pow (a : W.act w i = i.comp τ.toRingEquiv.toRingHom) (n : ℕ) :
    W.act (w^n) i = i.comp (τ^n).toRingEquiv.toRingHom := by
  induction n with
  | zero => rw [pow_zero,pow_zero,act_one];rfl
  | succ n ih => rw [pow_succ,pow_succ];exact act_times ih a

theorem fixes_difference (h : W.act w i = W.act u i) : w*u⁻¹ ∈ W.sub (W.act u i) :=
  sub_act.mpr (by rw [← act_mul,mul_assoc,inv_mul_cancel,mul_one,h])

theorem fixes_scaled (a : W.act w i = i.comp τ.toRingEquiv.toRingHom)
    (b : W.act u i = i.comp τ.toRingEquiv.toRingHom) : w*u⁻¹ ∈ W.sub i := by
  have r := sub_act.mp (fixes_difference (a.trans b.symm))
  rw [b,act_comp] at r
  exact sub_act.mpr ((RingHom.cancel_right (f := τ.toRingEquiv.toRingHom)
    τ.surjective).mp r)

theorem split_cyclic [IsGalois E F] (g : ∀ σ, σ ∈ Submonoid.powers τ)
    (a : W.act w i = i.comp τ.toRingEquiv.toRingHom) :
    ∀ v ∈ W.sub (i.comp (algebraMap E F)), ∃ x ∈ W.sub i, ∃ n : ℕ, v = x * w^n := by
  intro v h
  obtain ⟨σ,b⟩ := over_open h
  obtain ⟨n,rfl⟩ := g σ
  exact ⟨_, fixes_scaled b (act_pow a n), n, (inv_mul_cancel_right ..).symm⟩
end WeilDescent
end ReturnComparison.Gaussian
