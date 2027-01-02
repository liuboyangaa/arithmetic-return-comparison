import Gaussian.FreeBlock

noncomputable section
namespace ReturnComparison.Gaussian
namespace Window
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits Counted
open GaussianFoundations GaussianFoundations.Converse

universe u v u' v'
variable {A : Type u} [Category.{v} A] [Abelian A] [MonoidalCategory A]
    {C : Type u'} [Category.{v'} C] [Abelian C] [MonoidalCategory C] [BraidedCategory C]

/-- Generation by finite sums, tensor products and arbitrary subquotients.
Closure under extensions is not required. -/
def Generates (X : Set A) : Prop :=
  ∀ R : ObjectProperty A, R.IsMonoidal → R.IsClosedUnderSubobjects →
    R.IsClosedUnderQuotients → R.IsClosedUnderBinaryProducts →
    (∀ Y ∈ X, R Y) → R = ⊤

theorem gaussian_generator (L : Lin) [World L] : Generates {free L .block} :=
  fun R _ _ _ _ h => block_generates L R (h _ rfl)

variable {P : A ⥤ C} [PreservesFiniteLimits P] [PreservesFiniteColimits P] (s : Relative P)

omit [Abelian A] [PreservesFiniteLimits P] [PreservesFiniteColimits P] in
include s in
theorem generic_not_generated (Z : ℕ → C) : ¬ Generates (Set.range Z) := by
  intro h
  have e := h (hull Z) (generic_monoidal s.rank _) inferInstance inferInstance inferInstance
    (by rintro _ ⟨n,rfl⟩; exact entry _ _)
  obtain ⟨t,l,j⟩ := missed_rank s Z
  obtain ⟨X,i,k⟩ := s.ranks t l
  exact j _ (map_unit P s.unit s.tensor i) k (by rw [e];trivial)

variable [BraidedCategory A]

theorem coherent_not_generated (g : FlatRules (s.r ∘ P.obj))
    (c : Covers (torsionFree (s.r ∘ P.obj)).ι) (S : ℕ → A) :
    ¬ Generates (Set.range S) := by
  intro h
  choose V q e using fun n => c (S n)
  let U := fun n => (V n).obj
  have b : ∀ n, torsionFree (s.r ∘ P.obj) (U n) := fun n => (V n).property
  have w := h (hull U) (monoidal g U b) inferInstance inferInstance inferInstance
    (by rintro _ ⟨n,rfl⟩; exact (hull U).prop_of_epi (q n) (entry U n))
  obtain ⟨X,_,j,_⟩ := proper s U
  exact j (by rw [w];trivial)

end Window
end ReturnComparison.Gaussian
