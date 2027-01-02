import Gaussian.MovingDoubles
import Gaussian.CoherentTwists
import Gaussian.CommonShift
import Gaussian.IntrinsicLimits
import GaussianModel.Foundations.Sheaves.Main

/-! Concrete consequences for every original World, with the
standard sheaves instance. The source consumes only two cases
of the constant-sequence conclusion of relative closure. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace Profile
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open GaussianFoundations GaussianFoundations.Converse GaussianFoundations.Statement
universe u v u' v'
variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [Abelian B]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [Abelian D]
  {A : Arithmetic.Measures B} (L : Lin) [World L]

theorem coherent_twists (v : Arithmetic.Shift A) (h : Arithmetic.ConstantTail A)
    (a : ∃ X, Arithmetic.Neutral A X ∧ A.rank X = 1/2) :
    ¬ ∃ e : B ≌ Obj L, ∀ X Y, Grading.Twist (e.functor.obj (X ⊗ Y))
      (e.functor.obj X ⊗ e.functor.obj Y) := by
  rintro ⟨e,m⟩
  obtain ⟨s⟩ := Arithmetic.source v h a
  exact Grading.no_twisted_equivalence (grading L) s (detects L) e m

theorem quotient_twists (h : Arithmetic.ConstantTail A)
    (a : ∃ X, Arithmetic.Neutral A X ∧ A.rank X = 1/2)
    (F : B ⥤ D) [F.Additive] (m : ∀ X Y, F.obj (X ⊗ Y) ≅ F.obj X ⊗ F.obj Y)
    (z : ∀ X, 𝟙 (F.obj X) = 0 → A.rank X = 0) :
    ¬ Nonempty (Grading.Assignment D (Generic L)) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  obtain ⟨s⟩ := Arithmetic.generic_source h a F m z
  exact Grading.canonical_twists (grading L) s

theorem moving_generic (h : Arithmetic.ConstantTail A)
    (a : ∃ X, Arithmetic.Neutral A X ∧ A.rank X = 1/2)
    (F : B ⥤ D) [F.Additive] (m : ∀ X Y, F.obj (X ⊗ Y) ≅ F.obj X ⊗ F.obj Y)
    (z : ∀ X, 𝟙 (F.obj X) = 0 → A.rank X = 0) :
    ¬ Nonempty (Grading.Moving D (Generic L)) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  obtain ⟨s⟩ := Arithmetic.generic_source h a F m z
  rintro ⟨u⟩
  exact Grading.no_moving (grading L) (Serre.project _) (Serre.unit _) (Serre.tensor _) s u

theorem quotient_reverse (h : Arithmetic.ConstantTail A)
    (a : ∃ X, Arithmetic.Neutral A X ∧ A.rank X = 1/2)
    (F : B ⥤ D) [F.Additive] (m : ∀ X Y, F.obj (X ⊗ Y) ≅ F.obj X ⊗ F.obj Y)
    (z : ∀ X, 𝟙 (F.obj X) = 0 → A.rank X = 0) :
    ¬ ∃ e : Generic L ≌ D, ∀ X Y, Nonempty (e.functor.obj (X ⊗ Y) ≅
      e.functor.obj X ⊗ e.functor.obj Y) := by
  rintro ⟨e,j⟩
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  exact Grading.canonical (grading L) ((Grading.both e j).mpr
    (Arithmetic.generic_source h a F m z))

theorem fails_tail : ¬ Common.Tail (Obj L) := by
  intro t
  let P := Grading.torsion (grading L)
  have := preservesBinaryBiproducts_of_preservesBiproducts (Serre.project P)
  exact Grading.canonical (grading L) (Arithmetic.generic_source (Common.of_tail t)
    (Common.half _) (Serre.project P) (Serre.tensor P) (fun X => (Serre.zero P X).mp))

theorem incompatible {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C]
    [SymmetricCategory C] [Numbers C] [Rules C] {P : Type} (τ : Twists C P)
    (p : P) (t : Common.Tail C) :
    ¬ ∃ e : C ≌ Obj L, ∀ X Y, Grading.Twist (e.functor.obj (X ⊗ Y))
      (e.functor.obj X ⊗ e.functor.obj Y) :=
  coherent_twists L (Common.shift τ p) (Common.of_tail t) (Common.half C)

end Profile
end ReturnComparison.Gaussian
