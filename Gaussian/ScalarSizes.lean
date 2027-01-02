import Gaussian.ScalarSequences

noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Lin.Sub
open ShtukaTheory ShtukaTheory.ModelOverPrimes
open Filter Scalars
open scoped Classical
namespace ScalarActions
variable {L : Lin} [World L] {A B : Zones L} {f g : L.Map Unit Unit}
    {U V W : L.Div} {x y : Qbar} {a b : ℕ → Qbar}

open NumberField

def powers (x : 𝓞 Qbar) : ringSeq := by
  refine ⟨fun D => x.val ^ (D ^ 2),show Moderate _ from
    ⟨fun D => x.property.pow _,⟨IntermediateField.adjoin ℚ {x.val},
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _),
      fun D => pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _⟩,?_⟩⟩
  obtain ⟨c,r⟩ := (((AlgebraicPrime.locConst_abs x.val).map Real.log).finite_image {0}).bddAbove
  refine ⟨c,.of_forall fun D v h => ?_⟩
  have m : Real.log (v.abs x.val) ≤ c := r ⟨v,by simp [h],rfl⟩
  have l := Real.le_exp_log (v.abs x.val)
  rw [map_pow,show (D : ℝ)^2 = ((D^2 : ℕ) : ℝ) by push_cast;rfl,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (v.abs.nonneg _) (l.trans (Real.exp_le_exp.mpr m)) _

def diag (a : ℕ → Qbar) : Big := fun D => a D • 1

theorem admissible (h : Moderate a) : (diag a).Admissible := by
  obtain ⟨K,d,k⟩ := h.field
  obtain ⟨c,r⟩ := h.growth
  let l := fun v : AlgebraicPrime => if v.p = 0 then c else 0
  have s : AlgebraicPrime.Simple l :=
    ⟨(AlgebraicPrime.locConst_p id).map (fun p => if p = 0 then c else 0),{0},
      fun v m => by simp [l,show v.p ≠ 0 by simpa using m]⟩
  have i (D : ℕ) (v : AlgebraicPrime) (p : v.p ≠ 0) :
      v.abs (a D) ≤ 1 := AlgebraicPrime.abs_le_one (v.zero_or_prime.resolve_left p) (h.alg D)
  refine ⟨l,s,⟨K,d,.of_forall fun D u w => ?_⟩,⟨{0},.of_forall fun D v p u w => ?_⟩,
    fun v ε e => ?_⟩
  · by_cases t : u = w
    · simpa [diag,t] using k D
    simp [diag,t]
  · by_cases t : u = w
    · simpa [diag,t] using i D v (by simpa using p)
    simp [diag,t]
  · filter_upwards [r] with D m
    intro u w
    by_cases t : u = w
    · have f : v.abs (a D) ≤ Real.exp ((D : ℝ)^2 * l v) := by
        by_cases p : v.p = 0
        · simpa [l,p] using m v p
        · simpa [l,p] using i D v p
      simpa [diag,t] using f.trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right e.le) (by positivity)))
    simp [diag,t,(Real.exp_pos _).le]

end ScalarActions
end ReturnComparison.Gaussian
