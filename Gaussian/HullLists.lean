import Gaussian.ProperHull

noncomputable section
namespace ReturnComparison.Gaussian
namespace Window
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits Counted
universe u v u' v'
variable {A : Type u} [Category.{v} A] [Abelian A] [MonoidalCategory A]
  {C : Type u'} [Category.{v'} C] [Abelian C]
  {X Y V W : A}

variable [MonoidalCategory C] {P : A ⥤ C} {r : A → ℝ}

def Trim (P : A ⥤ C) (r : A → ℝ) : Prop :=
  ∀ Z, ∃ X, torsionFree r X ∧ Occurs (P.obj X) Z

theorem both_lists (c : Covers (torsionFree r).ι) (t : Trim P r)
    (S : ℕ → A) (Z : ℕ → C) :
    ∃ U : ℕ → A, (∀ n, torsionFree r (U n)) ∧
      (∀ n, hull U (S n)) ∧ (∀ n, hull (P.obj ∘ U) (Z n)) := by
  choose V q h using fun n => c (S n)
  choose W y j using fun n => t (Z n)
  obtain ⟨f,o⟩ := exists_surjective_nat (ℕ ⊕ ℕ)
  let U := (Sum.elim (fun n => (V n).obj) W) ∘ f
  refine ⟨U,?_,?_,?_⟩
  · intro n
    dsimp only [U,Function.comp_apply]
    cases f n with
    | inl i => exact (V i).property
    | inr i => exact y i
  · intro n
    obtain ⟨k,l⟩ := o (Sum.inl n)
    have a : U k = (V n).obj := by simp [U,l]
    have b : hull U (V n).obj := a ▸ entry U k
    exact (hull U).prop_of_epi (q n) b
  · intro n
    obtain ⟨k,l⟩ := o (Sum.inr n)
    have a : (P.obj ∘ U) k = P.obj (W n) := by simp [U,l]
    exact downward _ (show hull (P.obj ∘ U) (P.obj (W n)) from a ▸ entry _ k) (j n)

theorem all_shifts (U : ℕ → A) (S : ℕ → ℝ → A)
    (step : ∀ n x y, x ≤ y → ∃ i : S n x ⟶ S n y, Mono i)
    (a : ∀ n (k : ℕ), hull U (S n k)) : ∀ n x, hull U (S n x) := by
  intro n x
  obtain ⟨k,h⟩ := exists_nat_gt x
  obtain ⟨i,_⟩ := step n x k h.le
  exact (hull U).prop_of_mono i (a n k)

end Window
end ReturnComparison.Gaussian
