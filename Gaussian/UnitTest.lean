import Gaussian.KeepFlags
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Preadditive.Basic

/-! The obstruction survives any unital ring homomorphism.
The functor we exclude is an ordinary fully faithful functor.
No additivity or monoidal structure is required of it. -/
noncomputable section
namespace ReturnComparison.Gaussian
open CategoryTheory CategoryTheory.MonoidalCategory
open scoped MonoidalCategory
namespace MatrixObstruction
variable {C A : Type*} [Category C] [Category A] [MonoidalCategory C]

theorem HasBlock.map {R T : Type*} [Ring R] [Ring T] (h : HasBlock R) (f : R →+* T) :
    HasBlock T := by
  obtain ⟨a,b,e⟩ := h
  exact ⟨f a,f b,by simpa using congrArg f e⟩

theorem HasBlock.not_comm {R : Type*} [Ring R] [Nontrivial R] (h : HasBlock R) :
    ∃ f g : R, f*g ≠ g*f := by
  obtain ⟨a,b,e⟩ := h
  exact ⟨a,b,fun c => by simp [c] at e⟩

theorem scalars (f g : (𝟙_ C) ⟶ (𝟙_ C)) : f ≫ g = g ≫ f := by
  apply (cancel_epi (λ_ (𝟙_ C)).hom).mp
  have h (a : 𝟙_ C ⟶ 𝟙_ C) : a ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ a := by
    rw [unitors_equal, rightUnitor_naturality]
  calc
    _ = (f ⊗ₘ g) ≫ (λ_ (𝟙_ C)).hom := by
      rw [MonoidalCategory.tensorHom_def,Category.assoc,leftUnitor_naturality,← Category.assoc _ (λ_ (𝟙_ C)).hom,h, Category.assoc]
    _ = _ := by
      rw [tensorHom_def',Category.assoc,h,← Category.assoc,leftUnitor_naturality,Category.assoc]

theorem no_full [Preadditive A] [Nontrivial (End (𝟙_ C))]
    (F : C ⥤ A) [F.Full] [F.Faithful] (h : HasBlock (End (F.obj (𝟙_ C)))) : False := by
  let : Nontrivial (End (F.obj (𝟙_ C))) :=
    Function.Injective.nontrivial (f := fun f : End (𝟙_ C) => (F.map f : End _)) F.map_injective
  obtain ⟨f,g,n⟩ := h.not_comm
  apply n
  change g ≫ f = f ≫ g
  simpa using congrArg (fun j => F.map j) (scalars (F.preimage g) (F.preimage f))

end MatrixObstruction
end ReturnComparison.Gaussian
