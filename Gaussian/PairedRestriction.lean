import Gaussian.HullLists

/-! In the relative closure, retain any two countable lists and
all subquotients of their ambient words. The ordinary countability
obstruction of PlainSeparation is lost on this pair of subcategories. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace Window
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits Counted
universe u v u' v'
variable {A : Type u} [Category.{v} A] [Abelian A] [MonoidalCategory A]
  {C : Type u'} [Category.{v'} C] [Abelian C]
  {X Y V W : A}

theorem same_bundles (U : ℕ → A) (r : A → ℝ) (Z : (hull U).FullSubcategory) :
    torsionFree (r ∘ (hull U).ι.obj) Z ↔ torsionFree r Z.obj := by
  have := exact_limits U
  constructor
  · intro h V i _ t
    let Y : (hull U).FullSubcategory := ⟨V,(hull U).prop_of_mono i Z.property⟩
    let f : Y ⟶ Z := ObjectProperty.homMk i
    have : Mono f := (hull U).ι.mono_of_mono_map (show Mono i from inferInstance)
    have j := (hull U).ι.congr_map (h f t)
    rw [(hull U).ι.map_id,(hull U).ι.map_zero] at j
    exact j
  · intro h V i _ t
    apply (hull U).ι.map_injective
    rw [(hull U).ι.map_id,(hull U).ι.map_zero]
    exact h ((hull U).ι.map i) t

variable [BraidedCategory A] [MonoidalCategory C] [BraidedCategory C]
    {P : A ⥤ C} [PreservesFiniteLimits P] [PreservesFiniteColimits P] (s : Relative P)

theorem restriction (g : FlatRules (s.r ∘ P.obj))
    (c : Covers (torsionFree (s.r ∘ P.obj)).ι) (t : Trim P (s.r ∘ P.obj))
    (S : ℕ → A) (Z : ℕ → C) :
    ∃ U : ℕ → A, (∀ n, torsionFree (s.r ∘ P.obj) (U n)) ∧
      (∀ n, hull U (S n)) ∧ (∀ n, hull (P.obj ∘ U) (Z n)) ∧
      (hull U).IsMonoidal ∧ (hull (P.obj ∘ U)).IsMonoidal ∧
      Presented (hull U).FullSubcategory ∧ Presented (hull (P.obj ∘ U)).FullSubcategory ∧
      Covers (torsionFree ((s.r ∘ P.obj) ∘ (hull U).ι.obj)).ι ∧
      (∀ Y, hull (P.obj ∘ U) Y →
        ∃ X, hull U X ∧ torsionFree (s.r ∘ P.obj) X ∧ Occurs (P.obj X) Y) ∧
      (∃ X, Rigid.UnitObj X ∧ ¬ hull U X ∧ ¬ hull (P.obj ∘ U) (P.obj X)) := by
  obtain ⟨U,b,h,k⟩ := both_lists c t S Z
  exact ⟨U,b,h,k,monoidal g U b,generic_monoidal s.rank _,presented _,presented _,
    covers g U b,trimmed P s.unit s.tensor U g b,proper s U⟩

end Window
end ReturnComparison.Gaussian
