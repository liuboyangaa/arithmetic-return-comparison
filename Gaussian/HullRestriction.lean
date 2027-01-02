import Gaussian.HullCuts

noncomputable section
namespace ReturnComparison.Gaussian
namespace Window
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits Counted
universe u v u' v'
variable {A : Type u} [Category.{v} A] [Abelian A] [MonoidalCategory A]
  {C : Type u'} [Category.{v'} C] [Abelian C]
  {X Y V W : A}

variable [MonoidalCategory C] (P : A ⥤ C) [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    (e : P.obj (𝟙_ A) ≅ 𝟙_ C) (m : ∀ X Y, P.obj (X ⊗ Y) ≅ P.obj X ⊗ P.obj Y)
    (U : ℕ → A)

def evalIso (w : Word) : P.obj (eval U w) ≅ eval (P.obj ∘ U) w := by
  have := P.additive_of_preserves_binary_products
  have := preservesBinaryBiproducts_of_preservesBiproducts P
  induction w with
  | unit => exact e
  | entry n => exact Iso.refl _
  | sum _ _ i j => exact P.mapBiprod _ _ ≪≫ biprod.mapIso i j
  | prod _ _ i j => exact m _ _ ≪≫ (i ⊗ᵢ j)

include e m in
theorem restricts (x : hull U X) : hull (P.obj ∘ U) (P.obj X) := by
  obtain ⟨a,k⟩ := x
  exact ⟨a,(Occurs.iso (evalIso P e m U a).symm).trans (k.map P)⟩

def restrict : (hull U).FullSubcategory ⥤ (hull (P.obj ∘ U)).FullSubcategory :=
  (hull (P.obj ∘ U)).lift ((hull U).ι ⋙ P) (fun X => restricts P e m U X.property)

theorem restrict_limits : PreservesFiniteLimits (restrict P e m U) := by
  have := exact_limits U
  have : PreservesFiniteLimits (restrict P e m U ⋙ (hull (P.obj ∘ U)).ι) :=
    inferInstanceAs (PreservesFiniteLimits ((hull U).ι ⋙ P))
  exact preservesFiniteLimits_of_reflects_of_preserves _ (hull (P.obj ∘ U)).ι

theorem restrict_colimits : PreservesFiniteColimits (restrict P e m U) := by
  have := exact_colimits U
  have : PreservesFiniteColimits (restrict P e m U ⋙ (hull (P.obj ∘ U)).ι) :=
    inferInstanceAs (PreservesFiniteColimits ((hull U).ι ⋙ P))
  exact preservesFiniteColimits_of_reflects_of_preserves _ (hull (P.obj ∘ U)).ι

omit [PreservesFiniteColimits P] in
include e m in
theorem trimmed {r : A → ℝ} (g : FlatRules r) (b : ∀ n, torsionFree r (U n))
    (Y : C) (k : hull (P.obj ∘ U) Y) :
    ∃ X, hull U X ∧ torsionFree r X ∧ Occurs (P.obj X) Y := by
  obtain ⟨a,q⟩ := k
  exact ⟨_,word U a,eval_bundle g U b a,(Occurs.iso (evalIso P e m U a)).trans q⟩

end Window
end ReturnComparison.Gaussian
