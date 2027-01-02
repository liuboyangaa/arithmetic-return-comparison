import Gaussian.CountablePresentation
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.Tactic.DeriveCountable

noncomputable section
namespace ReturnComparison.Gaussian
namespace Window
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits Counted
universe u v
variable {A : Type u} [Category.{v} A] [Abelian A] [MonoidalCategory A]

inductive Word
  | unit
  | entry (n : ℕ)
  | sum (a b : Word)
  | prod (a b : Word)
  deriving Countable

def eval (U : ℕ → A) : Word → A
  | .unit => 𝟙_ A
  | .entry n => U n
  | .sum a b => eval U a ⊞ eval U b
  | .prod a b => eval U a ⊗ eval U b

def hull (U : ℕ → A) : ObjectProperty A :=
  fun X => ∃ a, Occurs (eval U a) X

variable (U : ℕ → A)

theorem word (a : Word) : hull U (eval U a) := ⟨a,Occurs.iso (Iso.refl _)⟩

theorem entry (n : ℕ) : hull U (U n) := word U (.entry n)

theorem downward {X Y : A} (x : hull U X) (h : Occurs X Y) : hull U Y := by
  obtain ⟨a,m⟩ := x
  exact ⟨a,m.trans h⟩

instance : (hull U).IsClosedUnderSubobjects where
  prop_of_mono f _ x := downward U x ⟨_,f,𝟙 _,inferInstance,inferInstance⟩

instance : (hull U).IsClosedUnderQuotients where
  prop_of_epi f _ x := downward U x ⟨_,𝟙 _,f,inferInstance,inferInstance⟩

instance : (hull U).ContainsUnit where
  prop_unit := word U .unit

open scoped ZeroObject

instance : (hull U).ContainsZero where
  exists_zero := ⟨0,isZero_zero _,(hull U).prop_of_mono (0 : 0 ⟶ U 0) (entry U 0)⟩

theorem sum {X Y : A} (x : hull U X) (y : hull U Y) : hull U (X ⊞ Y) := by
  obtain ⟨a,V,i,p,m,e⟩ := x
  obtain ⟨b,W,j,q,n,t⟩ := y
  exact ⟨.sum a b,V ⊞ W,biprod.map i j,biprod.map p q,biprod.map_mono i j,biprod.map_epi p q⟩

instance : (hull U).IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    have h := sum U (p.prop_diag_obj (.mk .left)) (p.prop_diag_obj (.mk .right))
    refine (hull U).prop_of_iso (biprod.isoProd _ _ ≪≫ ?_) h
    exact IsLimit.conePointUniqueUpToIso (prodIsProd _ _)
      ((IsLimit.postcomposeHomEquiv (diagramIsoPair p.diag) _).2 p.isLimit)

instance : (hull U).IsClosedUnderFiniteProducts := .mk'

theorem abelian : Nonempty (Abelian (hull U).FullSubcategory) := ⟨inferInstance⟩

end Window
end ReturnComparison.Gaussian
