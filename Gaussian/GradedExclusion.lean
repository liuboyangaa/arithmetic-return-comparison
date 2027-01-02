import Gaussian.GradedTensor
import Mathlib.Algebra.Order.Archimedean.Real.Basic

noncomputable section
namespace ReturnComparison.Gaussian
namespace Grading
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
universe u v u' v'
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]

variable (R : Data C) {X Y : C} {m n : ℕ}

/-- Every finite prefix gives a support bound on the same head. -/
theorem descend (x : High R 1 X) (Q : ℕ → C)
    (q : ∀ j, Rel R (Q j) (X ⊗ Q (j+1))) (n j : ℕ) : High R n (Q j) := by
  induction n generalizing j with
  | zero => exact high_zero R _
  | succ n ih =>
    apply (q j).2
    rw [Nat.add_comm]
    exact high_tensor R x (ih (j+1))

theorem divisor (Q : ℕ → C) (q : ∀ j, Rel R (Q j) (X ⊗ Q (j+1)))
    (n : R.total (Q 0) ≠ 0) : ¬ High R 1 X := by
  intro x
  exact n ((R.detects _).mpr (fun j => descend R x Q q (j+1) 0 j (Nat.lt_succ_self _)))

theorem no_diagram (X H : C) (d : Rel R H (X ⊞ X)) (P Q : ℕ → C)
    (p : ∀ j, Rel R (P j) (H ⊗ P (j+1)))
    (q : ∀ j, Rel R (Q j) (P 0 ⊗ Q (j+1)))
    (n : R.total (Q 0) ≠ 0) : False := by
  have e := divisor R Q q n
  have l (j : ℕ) : ¬ High R 1 (P j) := by
    induction j with
    | zero => exact e
    | succ j ih => exact fun h => ih ((p j).2 1 (by
        simpa only [zero_add] using high_tensor R (high_zero R H) h))
  have x : ¬ High R 1 X := by
    intro h
    have w : High R 1 (X ⊞ X) := by
      rw [high_one,Arithmetic.plus (R.coefficients 0), (high_one R X).mp h,add_zero]
    exact e ((p 0).2 1 (high_tensor R (d.2 1 w) (high_zero R _)))
  have b (j) := lower R (l j)
  have a := lower R x
  have c := d.1
  rw [Arithmetic.plus R.additive] at c
  have s (j : ℕ) : R.total (P (j+1)) + 1 ≤ R.total (P j) := by
    have k := (R.product H (P (j+1))).trans (p j).1
    have m : 2 ≤ R.total H := by linarith
    nlinarith [b (j+1)]
  have z (j : ℕ) : j + R.total (P j) ≤ R.total (P 0) := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.cast_succ]; linarith [s j]
  obtain ⟨j,h⟩ := exists_nat_gt (R.total (P 0))
  linarith [z j,b j]

theorem no_chains (X : C) (P Q : ℕ → C)
    (p : ∀ j, Rel R (P j) ((X ⊞ X) ⊗ P (j+1)))
    (q : ∀ j, Rel R (Q j) (P 0 ⊗ Q (j+1)))
    (n : R.total (Q 0) ≠ 0) : False := no_diagram R X _ (iso R (Iso.refl _)) P Q p q n

end Grading
end ReturnComparison.Gaussian
