import Gaussian.AdditiveMeasures

/-! Numerical obstructions to two successive tensor decompositions.
Only support bounds in the nonnegative grading are needed. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace Grading
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
universe u v u' v'
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]

structure Data (C : Type u) [Category.{v} C] [MonoidalCategory C] [Abelian C] where
  total : C → ℝ
  term : ℕ → C → ℝ
  additive : Arithmetic.Additive total
  coefficients (j : ℕ) : Arithmetic.Additive (term j)
  nonneg (X : C) : 0 ≤ total X
  detects (X : C) : total X = 0 ↔ ∀ j, term j X = 0
  integral (X : C) : ∃ n : ℕ, term 0 X = n
  bound (X : C) : term 0 X ≤ total X
  product (X Y : C) : total X * total Y ≤ total (X ⊗ Y)
  vanishing (X Y : C) (n : ℕ) :
    (∀ i j : ℕ, i + j = n → term i X = 0 ∨ term j Y = 0) → term n (X ⊗ Y) = 0

variable (R : Data C) {X Y : C} {m n : ℕ}

def High (n : ℕ) (X : C) : Prop := ∀ j, j < n → R.term j X = 0

theorem high_zero (X : C) : High R 0 X := fun _ h => (Nat.not_lt_zero _ h).elim

theorem high_tensor (x : High R m X) (y : High R n Y) : High R (m+n) (X ⊗ Y) := by
  intro k l
  apply R.vanishing
  intro i j h
  by_cases p : i < m
  · exact Or.inl (x _ p)
  · exact Or.inr (y _ (by omega))

theorem high_one (X : C) : High R 1 X ↔ R.term 0 X = 0 := by
  refine ⟨fun h => h 0 (by omega), fun h j p => ?_⟩
  rwa [show j = 0 by omega]

theorem lower (x : ¬ High R 1 X) : 1 ≤ R.total X := by
  obtain ⟨n,e⟩ := R.integral X
  have p : 0 < n := Nat.pos_of_ne_zero fun a =>
    x ((high_one R X).mpr (by rw [e,a,Nat.cast_zero]))
  exact le_trans (by rw [e];exact_mod_cast (show 1 ≤ n from p)) (R.bound X)

/-- X is at least as large as Y, and has no components below the
first possible nonzero degree of Y. -/
def Rel (X Y : C) : Prop := R.total Y ≤ R.total X ∧ ∀ n, High R n Y → High R n X

theorem iso (e : X ≅ Y) : Rel R X Y := by
  refine ⟨(Arithmetic.value_iso R.additive e).ge,fun n h j l => ?_⟩
  rw [Arithmetic.value_iso (R.coefficients j) e,h j l]

end Grading
end ReturnComparison.Gaussian
