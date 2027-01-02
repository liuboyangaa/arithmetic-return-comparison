import Gaussian.GradeIntegral

noncomputable section
namespace ReturnComparison.Gaussian
namespace Profile
open GaussianFoundations GaussianFoundations.Converse GaussianFoundations.Lin.Sub
open CategoryTheory CategoryTheory.MonoidalCategory GaussianFoundations.Statement GaussianFoundations.Sheaf
variable {L : Lin} [World L] [Sheaves L]
open Shape (Map)
variable {s t u : Shape} {E F : Obj L} {T : Grade}

theorem mass_le_rank (E : Obj L) : mass (grade 0) E ≤ rank E := by
  let N := E.shape.bound + 1
  have l : E.shape.bound ≤ N := Nat.le_succ _
  have e : rank E = ∑ n ∈ Finset.range N, (weight n : ℝ) * mass (grade n) E := by
    rw [rank_def,rnk.size_eq _ l,rnk.size_eq _ l,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => (mul_sub ..).symm
  rw [e]
  have h := Finset.single_le_sum (f := fun n => (weight n : ℝ) * mass (grade n) E)
    (s := Finset.range N) (fun n _ => mul_nonneg (weight n).coe_nonneg (nonneg _ _))
    (Finset.mem_range.mpr (show 0 < N from Nat.succ_pos _))
  simpa [weight] using h

theorem small (h : rank E < 1) (z : T.card = 0) : mass T E = 0 := by
  have p := lt_of_le_of_lt (mass_le_rank E) h
  have q := nonneg (grade 0) E
  obtain ⟨a,x⟩ := constant_integer E.top
  obtain ⟨b,y⟩ := constant_integer E.bot
  have e : mass T E = mass (grade 0) E := by
    unfold mass sizeAt
    rw [← rnk.of_grade _ T,← rnk.of_grade E.bot T,z]
  rw [e]
  unfold mass at p q ⊢
  rw [x,y] at p q ⊢
  have d : a < b+1 := by exact_mod_cast (show (a : ℝ) < b+1 by linarith)
  exact le_antisymm (sub_nonpos.mpr (by exact_mod_cast Nat.le_of_lt_succ d)) q

theorem rank_vanish (h : ∀ T, T.card < E.shape.bound → mass T E = 0) :
    rank E = 0 := by
  rw [rank_def,rnk.size_eq _ le_rfl,rnk.size_eq _ le_rfl,sub_eq_zero]
  apply Finset.sum_congr rfl
  intro n m
  exact congrArg (fun x => (weight n : ℝ) * x) (sub_eq_zero.mp
    (h (grade n) (by rw [card_grade]; exact Finset.mem_range.mp m)))

end Profile
end ReturnComparison.Gaussian
