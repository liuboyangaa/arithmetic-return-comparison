import Gaussian.CountSurvivors

noncomputable section
namespace ReturnComparison.Gaussian
namespace Counted
open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.MonoidalCategory Rigid
universe u v u' v' u'' v''
variable {A : Type u} [Category.{v} A] [Abelian A] [MonoidalCategory A]
  {D : Type u'} [Category.{v'} D] [Preadditive D]
  {C : Type u''} [Category.{v''} C] [Abelian C] [MonoidalCategory C] [BraidedCategory C]

def Ideal (T : ObjectProperty A) : Prop := ∀ {X}, T X → ∀ Y, T (X ⊗ Y)

theorem avoids (T : ObjectProperty A) [T.IsSerreClass] (i : Ideal T) (n : T ≠ ⊤)
    {X} (b : UnitObj X) : ¬ T X := by
  intro h
  obtain ⟨Y,⟨e⟩⟩ := b
  have j : T (𝟙_ A) := T.prop_of_iso e (i h Y)
  apply n
  exact top_unique (fun U _ => T.prop_of_iso (λ_ U) (i j U))

variable {P : A ⥤ C} (s : Relative P)

omit [Abelian A] in
include s in
theorem generic_ideal (T : ObjectProperty C) [T.IsSerreClass]
    (L : C ⥤ D) [L.IsLocalization T.isoModSerre] [L.Additive]
    (i : Ideal T) (n : T ≠ ⊤) : ¬ Presented D := by
  intro k
  have h : (𝟭 C).kernel ≤ T := fun _ e => T.prop_of_isZero e
  obtain ⟨t,j,l⟩ := misses _ (countable_survivors T L (𝟭 C) h k s.add s.pos
    (Arithmetic.value_iso s.add))
  obtain ⟨U,b,r⟩ := generic_abundance P s.unit s.tensor s.rank s.ranks t j
  exact l ⟨U,avoids T i n b,simple_invertible s.rank b,r⟩

variable [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  (T : ObjectProperty A) [T.IsSerreClass]
  (L : A ⥤ D) [L.IsLocalization T.isoModSerre] [L.Additive]

include s L in
theorem above_torsion (h : Serre.null (s.r ∘ P.obj) ≤ T) (k : Presented D) :
    {t | ∃ U, UnitObj U ∧ ¬ T U ∧ s.r (P.obj U) = t}.Countable := by
  rw [rank_kernel s] at h
  apply (countable_survivors T L P h k s.add s.pos (Arithmetic.value_iso s.add)).mono
  rintro t ⟨U,b,j,r⟩
  exact ⟨U,j,simple_invertible s.rank (map_unit P s.unit s.tensor b),r⟩

include s L in
theorem comparable_ideal (i : Ideal T) (n : T ≠ ⊤)
    (h : T ≤ Serre.null (s.r ∘ P.obj) ∨ Serre.null (s.r ∘ P.obj) ≤ T) :
    ¬ Presented D := by
  rcases h with h|h
  · exact torsion_quotient s T L h
  intro k
  obtain ⟨t,j,l⟩ := misses _ (above_torsion s T L h k)
  obtain ⟨U,b,r⟩ := s.ranks t j
  exact l ⟨U,b,avoids T i n b,r⟩

end Counted
end ReturnComparison.Gaussian
