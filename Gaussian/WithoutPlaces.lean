import Gaussian.WorldFibers
import Gaussian.TorsionPresentation

/-! No choice or existence of a finite place or line is required.
The categorical witness is intrinsic, including the strict relation. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace Profile
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open GaussianFoundations GaussianFoundations.Converse GaussianFoundations.Statement
open Arithmetic
universe u v
variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [Abelian B]
  {A : Arithmetic.Measures B} (L : Lin) [World L]

theorem absent : ¬ Witness (Obj L) := by
  intro h
  exact Grading.no_from_witness (grading L) h (detects_strict L)
    (CategoryTheory.Equivalence.refl (C := Obj L)) (fun _ _ => Grading.twist_iso (Iso.refl _))

theorem absolute (b : Arithmetic.Action A) (t : ConstantTail A)
    (a : ∃ X, Arithmetic.Neutral A X ∧ A.rank X = 1/2) :
    ¬ ∃ e : B ≌ Obj L, ∀ X Y, Grading.Twist (e.functor.obj (X ⊗ Y))
      (e.functor.obj X ⊗ e.functor.obj Y) := by
  rintro ⟨e,m⟩
  exact Grading.no_from_witness (grading L) (witness b t a) (detects_strict L) e m

theorem absolute_reverse (b : Arithmetic.Action A) (t : ConstantTail A)
    (a : ∃ X, Arithmetic.Neutral A X ∧ A.rank X = 1/2) :
    ¬ ∃ e : Obj L ≌ B, ∀ X Y, Nonempty (e.functor.obj (X ⊗ Y) ≅
      e.functor.obj X ⊗ e.functor.obj Y) := by
  rintro ⟨e,m⟩
  exact absent L ((intrinsic e m).mpr (witness b t a))

variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C]
    [Numbers C] [Rules C]

theorem common_action : Arithmetic.Action (Common.account C) where
  ranks _ h := Rules.rank_add h
  degrees _ h := Rules.degree_add h
  mono Q h _ := by
    have := Rules.left_exact ((Common.constant _).mpr h).1
    infer_instance
  fixed Q h r Z := by
    have k := ((Common.constant _).mpr h).1
    change rank Q = 1 at r
    have d : degree Q = 0 := h.1
    change rank (Q ⊗ Z) = rank Z ∧ degree (Q ⊗ Z) = degree Z
    simp [Rules.rank_tensor _ k,Rules.degree_tensor _ k,r,d]

theorem tail_excludes (t : Common.Tail C) :
    ¬ ∃ e : C ≌ Obj L, ∀ X Y, Grading.Twist (e.functor.obj (X ⊗ Y))
      (e.functor.obj X ⊗ e.functor.obj Y) :=
  absolute L common_action (Common.of_tail t) (Common.half C)

end Profile
end ReturnComparison.Gaussian
