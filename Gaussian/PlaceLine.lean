import Gaussian.RelativeClosure
import Mathlib.CategoryTheory.Abelian.Basic

/-! This is the portion of the coherent system needed in addition
to relative closure. The degree condition is only required for
tensoring with the single negative place line. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace Factor
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
universe u v u' v'
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]

structure Place (A : Closure C) where
  degree : C → ℝ
  iso {E F : C} : (E ≅ F) → degree E = degree F
  J : C
  i : J ⟶ 𝟙_ C
  mono : Mono i
  rank : A.rank J = 1
  nonzero : 𝟙 J ≠ 0
  negative : degree J < 0
  right (X : C) : A.neutral X → Mono (i ▷ X)
  product (X : C) : A.neutral X →
    degree (J ⊗ X) = A.rank J * degree X + A.rank X * degree J

theorem proper {A : Closure C} (V : Place A) {X : C}
    (x : A.neutral X) (r : A.rank X = 1) :
    ∃ f : V.J ⊗ X ⟶ X, Mono f ∧ ¬ Epi f := by
  have := V.right X x
  let f := (V.i ▷ X) ≫ (λ_ X).hom
  refine ⟨f,inferInstance,fun h => ?_⟩
  have : IsIso f := isIso_of_mono_of_epi _
  have k := V.iso (asIso f)
  rw [V.product X x,V.rank,r,one_mul,one_mul] at k
  exact V.negative.ne (add_left_cancel (k.trans (add_zero _).symm))

theorem nonzero_line {A : Closure C} (V : Place A) : V.i ≠ 0 := by
  have := V.mono
  intro k
  apply V.nonzero
  apply (cancel_mono V.i).mp
  rw [Category.id_comp,zero_comp,k]

def HasDoubles (A : Closure C) : Prop :=
  ∀ X, A.neutral X → A.rank X = 1/2 →
    A.neutral (X ⊞ X) ∧ A.rank (X ⊞ X) = A.rank X + A.rank X

end Factor
end ReturnComparison.Gaussian
