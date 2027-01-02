import Gaussian.BlockOrder
import GaussianModel.Foundations.CategoriesAndStructures.CategoryOfStructure.Code

noncomputable section
namespace ReturnComparison.Gaussian
namespace Coherent
open GaussianFoundations GaussianFoundations.Converse GaussianFoundations.Lin.Sub
open CategoryTheory CategoryTheory.MonoidalCategory GaussianFoundations.Statement GaussianFoundations.Sheaf
variable {L : Lin} [World L] [Sheaves L]

theorem eval_inj (b : Block) : Function.Injective (evaluate (L := L) b) := by
  intro X Y e
  exact le_antisymm ((evaluate_le b).mp e.le) ((evaluate_le b).mp e.ge)

theorem eval_sup (b : Block) (X Y : Subobject (BlockObj L)) :
    evaluate b (X ⊔ Y) = evaluate b X ⊔ evaluate b Y := by
  rw [evaluate,Converse.sub_sup,at_sup];rfl

theorem eval_inf (b : Block) (X Y : Subobject (BlockObj L)) :
    evaluate b (X ⊓ Y) = evaluate b X ⊓ evaluate b Y := by
  rw [evaluate,Converse.sub_inf,at_inf];rfl

theorem eval_top (b : Block) :
    evaluate b (⊤ : Subobject (BlockObj L)) = ⊤ := by
  rw [evaluate,sub_top,Fam.at,Fam.fib_top,reindex_top]

theorem eval_bot (b : Block) :
    evaluate b (⊥ : Subobject (BlockObj L)) = ⊥ := by
  have e : sub (⊥ : Subobject (BlockObj L)) = ⊥ :=
    (subIso (L := L) (s := .block)).map_bot
  rw [evaluate,e,Fam.at,Fam.fib_bot,reindex_bot]

theorem profile {b : Block} {Y : Subobject (BlockObj L)}
    {Q : L.Sub Unit} (q : Bdl Q) (e : evaluate b Y = sheaf Q) :
    rank (Y : Obj L) = rk Q ∧ degree (Y : Obj L) = -ht Q := by
  have p := values b Y
  rwa [e,sat_sheaf q,height_sheaf q] at p

end Coherent
end ReturnComparison.Gaussian
