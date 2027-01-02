import Gaussian.InverseTwists
import Gaussian.NeutralAction
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

noncomputable section
namespace ReturnComparison.Gaussian
namespace Rigid
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CategoryTheory.Preadditive Arithmetic
universe u v u' v'
variable {C : Type u} [Category.{v} C] [Abelian C] {U V X Y Z : C}
variable [MonoidalCategory C]
open Grading

theorem kernel_action (f : 𝟙_ C ⟶ 𝟙_ C) : f ▷ kernel f = 0 := by
  apply (cancel_mono ((λ_ (kernel f)).hom ≫ kernel.ι f)).mp
  rw [← leftUnitor_naturality,← Category.assoc,← whisker_exchange,Category.assoc,
    unitors_equal,rightUnitor_naturality,← unitors_equal,← Category.assoc,leftUnitor_naturality,
    Category.assoc,kernel.condition,comp_zero,zero_comp]

/-- The tensor kernel and the image of a unit endomorphism do
not meet. Only exact tensoring by this kernel is needed. -/
theorem disjoint (f : 𝟙_ C ⟶ 𝟙_ C)
    [ (tensorRight (kernel f)).PreservesMonomorphisms]
    [ (tensorRight (kernel f)).PreservesEpimorphisms] :
    𝟙 (image f ⊗ kernel f) = 0 := by
  let T := tensorRight (kernel f)
  have : Epi (T.map (factorThruImage f)) := T.map_epi _
  have : Mono (T.map (image.ι f)) := T.map_mono _
  change 𝟙 (T.obj (image f)) = 0
  apply (cancel_epi (T.map (factorThruImage f))).mp
  apply (cancel_mono (T.map (image.ι f))).mp
  rw [Category.comp_id,comp_zero,zero_comp,← T.map_comp,image.fac]
  exact kernel_action f

/-- Rank and degree on the coherent category. The generic case
can take degree zero. -/
structure System (M : Measures C) : Prop where
  ranks : Arithmetic.Additive M.rank
  degrees : Arithmetic.Additive M.degree
  one : M.rank (𝟙_ C) = 1
  mul : ∀ X Y, M.rank (X ⊗ Y) = M.rank X * M.rank Y
  bundle {T} (i : T ⟶ 𝟙_ C) [Mono i] : M.rank T = 0 → 𝟙 T = 0
  left {T} (i : T ⟶ 𝟙_ C) [Mono i] : (tensorRight T).PreservesMonomorphisms
  right {T} (i : T ⟶ 𝟙_ C) [Mono i] : (tensorRight T).PreservesEpimorphisms

end Rigid
end ReturnComparison.Gaussian
