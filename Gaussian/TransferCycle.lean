import Gaussian.CyclicNorm

/-! Along a single cycle the product of the Artin corrections
telescopes. The section on the embeddings is arbitrary. -/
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

omit [NumberField F] in
theorem cancels_at (i : F →+* Qbar) (x y : W.W) (e : W.act x i = W.act y i) :
    y⁻¹*x ∈ W.sub i :=
  sub_act.mpr (by rw [act_mul,e,← act_mul,inv_mul_cancel,act_one])

theorem telescopes (h : W.IsWeil) (i : F →+* Qbar) (w : W.W)
    (y : (F →+* Qbar) → W.W) (r : ∀ j, W.act (y j) i = j) (n : ℕ) :
    (∏ k ∈ Finset.range n, W.artin i
      ((y (W.act w (W.act (w^k) i)))⁻¹ * w * y (W.act (w^k) i))) =
      W.artin i ((y (W.act (w^n) i))⁻¹ * w^n * y i) := by
  induction n with
  | zero =>
    rw [Finset.range_zero, Finset.prod_empty,pow_zero,act_one,mul_one,inv_mul_cancel]
    exact (map_one (recip h i)).symm
  | succ n ih =>
    have a : (y (W.act w (W.act (w^n) i)))⁻¹ * w * y (W.act (w^n) i) ∈ W.sub i := by
      rw [mul_assoc]
      exact cancels_at i _ _ (by rw [act_mul,r,r])
    have b : (y (W.act (w^n) i))⁻¹ * w^n * y i ∈ W.sub i := by
      rw [mul_assoc]
      exact cancels_at i _ _ (by rw [act_mul,r,r])
    rw [Finset.prod_range_succ,ih,mul_comm,← (h.abelian _ i).mul _ a _ b,
      pow_succ' w n,act_mul]
    congr 1
    group

end WeilDescent

end ReturnComparison.Gaussian
