import Gaussian.ScalarGrowth

/-! Algebraic integer sequences with a common field of definition
and an archimedean bound on the original D² scale. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Lin.Sub
open ShtukaTheory ShtukaTheory.ModelOverPrimes
open Filter Scalars
open scoped Classical
namespace ScalarActions
variable {L : Lin} [World L] {A B : Zones L} {f g : L.Map Unit Unit}
    {U V W : L.Div} {x y : Qbar} {a b : ℕ → Qbar}

structure Moderate (a : ℕ → Qbar) : Prop where
  alg (D : ℕ) : IsIntegral ℤ (a D)
  field : ∃ K : IntermediateField ℚ Qbar, FiniteDimensional ℚ K ∧ ∀ D, a D ∈ K
  growth : ∃ c : ℝ, ∀ᶠ D : ℕ in atTop, ∀ v : AlgebraicPrime, v.p = 0 →
    v.abs (a D) ≤ Real.exp ((D : ℝ)^2 * c)

theorem sum_control {r s t u : ℝ} (d : 1 ≤ r)
    (h : s ≤ Real.exp (r * t)) (k : u ≤ Real.exp (r * t)) :
    s + u ≤ Real.exp (r * (t + Real.log 2)) := by
  have x := mul_le_mul_of_nonneg_right d (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
  rw [one_mul] at x
  rw [mul_add,Real.exp_add]
  refine (add_le_add h k).trans ?_
  rw [← mul_two]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)).mp x

theorem Moderate.add (h : Moderate a) (k : Moderate b) : Moderate (a+b) := by
  obtain ⟨K,_,m⟩ := h.field
  obtain ⟨F,_,q⟩ := k.field
  obtain ⟨c,r⟩ := h.growth
  obtain ⟨d,s⟩ := k.growth
  refine ⟨fun D => (h.alg D).add (k.alg D),⟨K ⊔ F,inferInstance,fun D => ?_⟩,
    max c d + Real.log 2,?_⟩
  · exact add_mem ((show K ≤ K ⊔ F from le_sup_left) (m D))
      ((show F ≤ K ⊔ F from le_sup_right) (q D))
  filter_upwards [r,s,eventually_ge_atTop 1] with D l j i
  intro v p
  have t : 1 ≤ (D : ℝ)^2 := one_le_pow₀ (by exact_mod_cast i)
  refine (v.abs.add_le (a D) (b D)).trans (sum_control t ?_ ?_)
  · exact (l v p).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity)))
  · exact (j v p).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity)))

theorem Moderate.mul (h : Moderate a) (k : Moderate b) : Moderate (a*b) := by
  obtain ⟨K,_,m⟩ := h.field
  obtain ⟨F,_,q⟩ := k.field
  obtain ⟨c,r⟩ := h.growth
  obtain ⟨d,s⟩ := k.growth
  refine ⟨fun D => (h.alg D).mul (k.alg D),⟨K ⊔ F,inferInstance,fun D => ?_⟩,
    c + d,?_⟩
  · exact mul_mem ((show K ≤ K ⊔ F from le_sup_left) (m D))
      ((show F ≤ K ⊔ F from le_sup_right) (q D))
  filter_upwards [r,s] with D l j
  intro v p
  rw [Pi.mul_apply,map_mul,mul_add,Real.exp_add]
  exact mul_le_mul (l v p) (j v p) (v.abs.nonneg _) (Real.exp_pos _).le

def ringSeq : Subring (ℕ → Qbar) where
  carrier := {a | Moderate a}
  zero_mem' := ⟨fun _ => isIntegral_zero,⟨⊥,inferInstance,fun _ => zero_mem _⟩,0,
    .of_forall fun _ _ _ => by simp⟩
  one_mem' := ⟨fun _ => isIntegral_one,⟨⊥,inferInstance,fun _ => one_mem _⟩,0,
    .of_forall fun _ _ _ => by simp⟩
  add_mem' := Moderate.add
  mul_mem' := Moderate.mul
  neg_mem' := by
    intro a h
    obtain ⟨l,⟨K,m,t⟩,⟨c,g⟩⟩ := (show Moderate a from h)
    exact ⟨fun D => (l D).neg,⟨K,m,fun D => neg_mem (t D)⟩,c,
      g.mono fun D k v p => by simpa using k v p⟩

end ScalarActions
end ReturnComparison.Gaussian
