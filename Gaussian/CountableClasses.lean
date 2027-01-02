import Gaussian.CountablePresentation
import Mathlib.Algebra.Order.Archimedean.Basic

noncomputable section
namespace ReturnComparison.Gaussian
namespace Counted
open CategoryTheory CategoryTheory.Limits
universe u v u' v' w
variable {C : Type u} [Category.{v} C] [Abelian C] {B : Type u'} [Category.{v'} B]
variable {D : Type w} {r : C → ℝ} {d : C → D}

/-- All simple subquotients in an image, including those that
are not themselves in the essential image of the functor. -/
def values (F : B ⥤ C) (d : C → D) : Set D :=
  {y | ∃ (X : B) (S : C), Simple S ∧ Occurs (F.obj X) S ∧ d S = y}

theorem countable_values (b : Presented B) (F : B ⥤ C)
    [F.PreservesMonomorphisms] [F.PreservesEpimorphisms]
    (g : Arithmetic.Additive r) (p : ∀ X, 𝟙 X ≠ 0 → 0 < r X)
    (h : ∀ {U V}, (U ≅ V) → d U = d V) :
    (values F d).Countable := by
  obtain ⟨U,t⟩ := b
  have q (X : C) : 0 ≤ r X := by
    by_cases m : 𝟙 X = 0
    · exact (Arithmetic.vacuous g X m).ge
    exact (p X m).le
  let s (n k : ℕ) := spectrum r d (1 / ((k:ℝ) + 1)) (F.obj (U n))
  have c : (⋃ n, ⋃ k, s n k).Countable :=
    Set.countable_iUnion fun n => Set.countable_iUnion fun k =>
      (finite_spectrum g q h (by positivity) _).countable
  apply c.mono
  rintro y ⟨X,S,j,a,rfl⟩
  obtain ⟨k,l⟩ := exists_nat_one_div_lt (p S (id_nonzero S))
  obtain ⟨n,m⟩ := t X
  exact Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨k,S,j,(m.map F).trans a,l.le,rfl⟩⟩

/-- Canonical isomorphism classes, with no rank labels in the conclusion. -/
def cls (X : C) : Set C := {Y | Nonempty (X ≅ Y)}

omit [Abelian C] in
theorem class_eq {X Y : C} : cls X = cls Y ↔ Nonempty (X ≅ Y) := by
  constructor
  · intro e
    have h : Y ∈ cls X := e.symm ▸ (show Y ∈ cls Y from ⟨Iso.refl Y⟩)
    exact h
  · rintro ⟨e⟩
    ext Z
    exact ⟨fun ⟨f⟩ => ⟨e.symm ≪≫ f⟩,fun ⟨f⟩ => ⟨e ≪≫ f⟩⟩

theorem countable_classes (b : Presented B) (F : B ⥤ C)
    [F.PreservesMonomorphisms] [F.PreservesEpimorphisms]
    (g : Arithmetic.Additive r) (p : ∀ X, 𝟙 X ≠ 0 → 0 < r X) :
    (values F cls).Countable :=
  countable_values b F g p (fun e => class_eq.mpr ⟨e⟩)

end Counted
end ReturnComparison.Gaussian
