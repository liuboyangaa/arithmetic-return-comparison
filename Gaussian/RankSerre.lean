import Gaussian.AdditiveMeasures
import Mathlib.CategoryTheory.Abelian.SerreClass.Localization

noncomputable section
namespace ReturnComparison.Gaussian
namespace Serre
open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open scoped ZeroObject
universe u v u' v'
variable {C : Type u} [Category.{v} C] [Abelian C] {r : C → ℝ}

theorem epi_value {X Y : C} (f : X ⟶ Y) [Epi f] (a : Arithmetic.Additive r) :
    r X = r (kernel f) + r Y := by
  have h := ShortComplex.exact_kernel f
  exact a _ (ShortComplex.ShortExact.mk' h (by dsimp;infer_instance) (by dsimp;infer_instance))

theorem mono_value {X Y : C} (f : X ⟶ Y) [Mono f] (a : Arithmetic.Additive r) :
    r Y = r X + r (cokernel f) := by
  have h := ShortComplex.exact_cokernel f
  exact a _ (ShortComplex.ShortExact.mk' h (by dsimp;infer_instance) (by dsimp;infer_instance))

def null (r : C → ℝ) : ObjectProperty C := fun X => r X = 0

theorem is_serre (a : Arithmetic.Additive r) (p : ∀ X, 0 ≤ r X) :
    (null r).IsSerreClass where
  exists_zero := ⟨0,isZero_zero _,Arithmetic.vacuous a _ (id_zero (C := C))⟩
  prop_of_mono f h := by
    unfold null at *
    have w := mono_value f a
    exact fun u => le_antisymm (by linarith [p (cokernel f)]) (p _)
  prop_of_epi f h := by
    unfold null at *
    have w := epi_value f a
    exact fun u => le_antisymm (by linarith [p (kernel f)]) (p _)
  prop_X₂_of_shortExact h e k := by
    unfold null at *
    rw [a _ h,e,k,zero_add]

end Serre
end ReturnComparison.Gaussian
