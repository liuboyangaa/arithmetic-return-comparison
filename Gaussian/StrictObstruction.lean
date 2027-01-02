import Gaussian.NeutralAction

/-! Positivity is forced by strict inclusions on the target side.
The test applies to the presentation of the image of Q₀ itself. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace Grading
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
universe u v u' v'
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]

variable (R : Data C) {X Y : C} {U V : C}
open CategoryTheory.ObjectProperty
open Arithmetic
variable {B : Type u'} [Category.{v'} B] [MonoidalCategory B] [Abelian B]
  (F : B ⥤ C) [F.PreservesZeroMorphisms] [PreservesBinaryBiproducts F]
  (m : ∀ X Y, Twist (F.obj (X ⊗ Y)) (F.obj X ⊗ F.obj Y))

include m in
theorem head_vanish (a : Arithmetic.Chains B) : R.total (F.obj (a.Q 0)) = 0 := by
  by_contra k
  have b := low_unit R k
  have step {Z U V : B} (e : Z ≅ U ⊗ V) : Rel R (F.obj Z) (F.obj U ⊗ F.obj V) :=
    chain R (iso _ (F.mapIso e)) (untwist R b (m U V))
  exact no_diagram R _ _ (iso R (F.mapBiprod a.X a.X)) (F.obj ∘ a.P) (F.obj ∘ a.Q)
    (fun j => step (a.first j)) (fun j => step (a.second j)) k


def DetectsStrict (R : Data C) : Prop :=
  ∀ Q : C, 𝟙 Q ≠ 0 → R.total Q = 0 → ∃ X Y : C, Strict X Y ∧
    ∀ U V, Twist U (Q ⊗ X) → Twist V (Q ⊗ Y) → ¬ Strict U V

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

theorem no_from_witness (w : Witness B) (t : DetectsStrict R) (e : B ≌ C)
    (p : ∀ X Y, Twist (e.functor.obj (X ⊗ Y)) (e.functor.obj X ⊗ e.functor.obj Y)) :
    False := by
  obtain ⟨a,g⟩ := w
  have b := head_vanish R e.functor p a
  have n : 𝟙 (e.functor.obj (a.Q 0)) ≠ 0 := by
    intro h
    apply a.survives
    apply e.functor.map_injective
    rw [e.functor.map_id,e.functor.map_zero,h]
  obtain ⟨X,Y,k,u⟩ := t _ n b
  have y := strict_map e.inverse (Iso.refl _) (Iso.refl _) k
  have z := strict_map e.functor (Iso.refl _) (Iso.refl _) (g _ _ y)
  have m (V : C) : Twist (e.functor.obj (a.Q 0 ⊗ e.inverse.obj V))
      (e.functor.obj (a.Q 0) ⊗ V) :=
    twist_congr (Iso.refl _) (Iso.refl _ ⊗ᵢ e.counitIso.app _) (p _ _)
  exact u _ _ (m X) (m Y) z

end Grading
end ReturnComparison.Gaussian
