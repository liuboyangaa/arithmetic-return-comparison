import Gaussian.RationalIdeles

/-! Every individual character of the rational idèle class group
has bounded order on its compact norm-one subgroup. -/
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


theorem bounded_order (χ : Class ℚ →ₜ* Circle) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ y : Class ℚ, pos y = 0 → χ y ^ n = 1 := by
  obtain ⟨N,n,l⟩ := exists_U_le_ker χ
  let C : Subgroup (Class ℚ) := ⟨⟨⟨{x | pos x = 0},by
    intro x y a b
    exact (pos_mul x y).trans ((congrArg₂ (· + ·) a b).trans (add_zero 0))⟩,by simp⟩,
    by intro x a;exact (pos_inv x).trans ((congrArg Neg.neg a).trans neg_zero)⟩
  have : CompactSpace C := isCompact_iff_compactSpace.mp isCompact_ker
  let f : C →* Circle := (χ.toMonoidHom.comp C.subtype)^2
  have o : IsOpen (f.ker : Set C) := by
    apply Subgroup.isOpen_of_mem_nhds
    have t := continuous_subtype_val.tendsto (1 : C)
    filter_upwards [t.eventually (rational_local n)] with u m
    change χ u.val ^ 2 = 1
    rw [← map_pow]
    exact l _ (m u.property)
  have := f.ker.quotient_finite_of_isOpen o
  refine ⟨2 * f.ker.index,mul_ne_zero two_ne_zero Subgroup.index_ne_zero_of_finite,fun y m => ?_⟩
  rw [pow_mul]
  have a : f ((⟨y,m⟩ : C) ^ f.ker.index) = 1 := f.ker.pow_index_mem _
  rw [map_pow] at a
  exact a

end WeilDescent
end ReturnComparison.Gaussian
