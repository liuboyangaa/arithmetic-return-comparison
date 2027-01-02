import Gaussian.TensorTowers
import Mathlib.Basic.Real.Basic

/-! Numerical consequences of relative closure, I, lines 10772–10786,
restricted to the neutral bundles. The field `sequence` is the
source assertion, not a claim to have formalized its construction. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace Factor
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
universe u v u' v'
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasZeroMorphisms C]

structure Closure (C : Type u) [Category.{v} C] [MonoidalCategory C] [HasZeroMorphisms C] where
  neutral : C → Prop
  rank : C → ℝ
  positive (A : C) : neutral A → 𝟙 A ≠ 0 → 0 < rank A
  nonzero (A : C) : neutral A → rank A = 1 → 𝟙 A ≠ 0
  product (A B : C) : neutral A → neutral B →
    neutral (A ⊗ B) ∧ rank (A ⊗ B) = rank A * rank B
  grades (r : ℝ) : 0 < r → ∃ I, neutral I ∧ rank I = r
  sequence (H : ℕ → C) : (∀ j, neutral (H j) ∧ rank (H j) = 1) →
    ∃ P : ℕ → C, (∀ j, neutral (P j) ∧ rank (P j) = 1) ∧
      ∀ j, Nonempty (P j ≅ H (j+1) ⊗ P (j+1))

theorem divisible (A : Closure C) {X : C} (h : A.neutral X) (n : 𝟙 X ≠ 0) :
    DivisibleBy X := by
  have r := A.positive X h n
  obtain ⟨I,i,p⟩ := A.grades _ (inv_pos.mpr r)
  obtain ⟨q,s⟩ := A.product X I h i
  rw [p,mul_inv_cancel₀ r.ne'] at s
  obtain ⟨P,u,w⟩ := A.sequence (fun _ => X ⊗ I) (fun _ => ⟨q,s⟩)
  exact ⟨P,fun _ => I,A.nonzero _ (u 0).1 (u 0).2,w⟩

end Factor
end ReturnComparison.Gaussian
