import Gaussian.WeilQuotients

/-! The real component of a rational norm-one idèle supported
at infinity has square one. -/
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


open NumberField.mixedEmbedding Module

theorem rational_arch (y : (mixedSpace ℚ)ˣ) (h : pos (archIdele y : Class ℚ) = 0) :
    y ^ 2 = 1 := by
  have d : finrank ℝ (mixedSpace ℚ) = 1 := by rw [mixedEmbedding.finrank,Module.finrank_self]
  obtain ⟨a,b⟩ := exists_smul_eq_of_finrank_eq_one d (one_ne_zero (α := mixedSpace ℚ)) y.val
  have t := inorm_eq_exp (archIdele y)
  rw [h,neg_zero,Real.exp_zero,inorm_eq,arch_archIdele,← b,mixedEmbedding.norm_smul,
    Module.finrank_self,pow_one,map_one,mul_one] at t
  simp only [ev_archIdele,norm_one,finprod_one,mul_one] at t
  have q : a^2 = 1 := by rw [← sq_abs,t,one_pow]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,← b,Algebra.smul_def,mul_one,← map_pow,q,map_one,Units.val_one]

theorem rational_local {N : ℕ} (n : N ≠ 0) :
    ∀ᶠ x : Class ℚ in 𝓝 1, pos x = 0 → x^2 ∈ U ℚ N := by
  have m : Continuous fun x : Class ℚ => (N : ℝ) * (3 * dist (toFlow ℚ 1) (toFlow ℚ x)) := by
    have := (toFlow ℚ).continuous
    fun_prop
  have j : (N : ℝ) * (3 * dist (toFlow ℚ 1) (toFlow ℚ 1)) < 1 := by simp
  filter_upwards [(m.tendsto 1).eventually (gt_mem_nhds j)]
    with x e t
  obtain ⟨y,u,j,r,_⟩ := exists_archIdele n (le_of_lt e)
  rw [mul_one,QuotientGroup.mk_mul] at r
  have k : (u : Class ℚ) ∈ U ℚ N := ⟨u,j,rfl⟩
  rw [r,pos_mul,pos_of_U k,add_zero] at t
  rw [r,mul_pow,← QuotientGroup.mk_pow,← map_pow,rational_arch y t,map_one,
    QuotientGroup.mk_one,one_mul]
  exact pow_mem k 2

end WeilDescent
end ReturnComparison.Gaussian
