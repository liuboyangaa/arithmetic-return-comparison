import Gaussian.PlaceLine
import Mathlib.Tactic.Linarith

/-! Numerical interface for the coherent category. Neutrality is
defined with ordinary subobjects. Only sums and exact decompositions
into a kernel and an image are needed here. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace Arithmetic
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
universe u v u' v'
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]

structure Measures (C : Type u) [Category.{v} C] [Abelian C] where
  rank : C → ℝ
  degree : C → ℝ
  empty (X : C) : 𝟙 X = 0 → rank X = 0
  positive (X : C) : 𝟙 X ≠ 0 → 0 < rank X ∨ (rank X = 0 ∧ 0 < degree X)
  iso {X Y : C} : (X ≅ Y) → degree X = degree Y
  sum (X Y : C) : rank (X ⊞ Y) = rank X + rank Y ∧
    degree (X ⊞ Y) = degree X + degree Y
  exact {X Y : C} (f : X ⟶ Y) : degree X = degree (kernel f) + degree (image f)

variable (D : Measures C)

def Neutral (X : C) : Prop :=
  D.degree X = 0 ∧ ∀ (U : C) (i : U ⟶ X) [Mono i], D.degree U ≤ 0

omit [MonoidalCategory C] in
theorem kernel_mono {X Y Z : C} (i : Z ⟶ X ⊞ Y) [Mono i] :
    Mono (kernel.ι (i ≫ biprod.fst) ≫ i ≫ biprod.snd) := by
  constructor
  intro U f g h
  apply (cancel_mono (kernel.ι (i ≫ biprod.fst))).mp
  apply (cancel_mono i).mp
  apply biprod.hom_ext
  · simp only [Category.assoc,kernel.condition,comp_zero]
  · simpa only [Category.assoc] using h

omit [MonoidalCategory C] in
theorem neutral_sum {X Y : C} (x : Neutral D X) (y : Neutral D Y) : Neutral D (X ⊞ Y) := by
  constructor
  · rw [(D.sum X Y).2,x.1,y.1,add_zero]
  intro U i h
  have := kernel_mono i
  rw [D.exact (i ≫ biprod.fst)]
  exact add_nonpos (y.2 _ (kernel.ι (i ≫ biprod.fst) ≫ i ≫ biprod.snd))
    (x.2 _ (image.ι (i ≫ biprod.fst)))

omit [MonoidalCategory C] in
theorem no_torsion {X : C} (h : Neutral D X) {U : C} (i : U ⟶ X) [Mono i]
    (r : D.rank U = 0) : 𝟙 U = 0 := by
  by_contra n
  rcases D.positive U n with p|p
  · exact p.ne' r
  · exact p.2.not_ge (h.2 U i)

end Arithmetic
end ReturnComparison.Gaussian
