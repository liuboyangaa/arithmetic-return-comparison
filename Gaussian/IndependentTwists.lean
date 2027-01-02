import Gaussian.GradedQuotient

/-! A different tensor factor may be chosen independently at each step.
We only use its right inverse, and only after localization. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace Grading
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
universe u v u' v'
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]

variable (R : Data C) {X Y : C} {m n : ℕ}
open CategoryTheory.ObjectProperty

theorem chain {Z : C} (a : Rel R X Y) (b : Rel R Y Z) : Rel R X Z :=
  ⟨b.1.trans a.1,fun n h => a.2 n (b.2 n h)⟩

theorem low_unit (e : R.total X ≠ 0) : ¬ High R 1 (𝟙_ C) :=
  divisor R (fun _ => X) (fun _ => iso R (λ_ X).symm) e

theorem right_weight (u : ¬ High R 1 (𝟙_ C)) (i : Rel R (𝟙_ C) (X ⊗ Y)) :
    1 ≤ R.total X := by
  apply lower
  intro h
  exact u (i.2 1 (high_tensor R h (high_zero R Y)))

theorem attach (X : C) (y : 1 ≤ R.total Y) : Rel R (X ⊗ Y) X := by
  refine ⟨le_trans ?_ (R.product X Y),fun n h => high_tensor R h (high_zero R Y)⟩
  exact le_mul_of_one_le_right (R.nonneg _) y

variable {D : Type u'} [Category.{v'} D] [Abelian D] (F : C ⥤ D)
  [F.IsLocalization (torsion R).isoModSerre] [F.Additive]

def Adjust (F : C ⥤ D) (X Y : C) : Prop :=
  ∃ I J, Nonempty (F.obj X ≅ F.obj (Y ⊗ I)) ∧ Nonempty (F.obj (𝟙_ C) ≅ F.obj (I ⊗ J))

theorem descend_adjust (u : ¬ High R 1 (𝟙_ C)) (a : Adjust F X Y) : Rel R X Y := by
  obtain ⟨I,J,⟨p⟩,⟨q⟩⟩ := a
  exact chain R (representative R F p) (attach R _ (right_weight R u (representative R F q)))

include R in
theorem no_adjusted (X : C) (P Q : ℕ → C)
    (p : ∀ j, Adjust F (P j) ((X ⊞ X) ⊗ P (j+1)))
    (q : ∀ j, Adjust F (Q j) (P 0 ⊗ Q (j+1)))
    (v : 𝟙 (F.obj (Q 0)) ≠ 0) : False := by
  have k : R.total (Q 0) ≠ 0 := fun h => v
    ((IsZero.iff_id_eq_zero _).mp ((SerreClassLocalization.isZero_obj_iff F (torsion R) _).mpr h))
  have u := low_unit R k
  exact no_chains R X P Q (fun j => descend_adjust R F u (p j))
    (fun j => descend_adjust R F u (q j)) k

end Grading
end ReturnComparison.Gaussian
