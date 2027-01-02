import Gaussian.BlockEvaluation

noncomputable section
namespace ReturnComparison.Gaussian
namespace Coherent
open GaussianFoundations GaussianFoundations.Converse GaussianFoundations.Lin.Sub
open CategoryTheory CategoryTheory.MonoidalCategory GaussianFoundations.Statement GaussianFoundations.Sheaf
variable {L : Lin} [World L] [Sheaves L]

theorem block_measure (L : Lin) [World L] [Sheaves L] :
    IsConstant (BlockObj L) ∧ rank (BlockObj L) = 1 ∧ degree (BlockObj L) = 0 := by
  let b : Block := Infinite.natEmbedding Site
  have t : (⊤ : Fam L .block).at b = ⊤ := by
    rw [Fam.at,Fam.fib_top,reindex_top]
  have h : hgt.size (⊤ : Fam L .block) = 0 := by
    rw [size_block hgt b,t,of_eq_height];simp
  refine ⟨Converse.isConstant h,?_,?_⟩
  · change rnk.size (⊤ : Fam L .block) - rnk.size (⊥ : Fam L .block) = 1
    rw [size_block rnk b,t,Number.size_bot,sub_zero,rank_of_eq_rk_sat]
    simp
  · change hgt.size (⊥ : Fam L .block) - hgt.size (⊤ : Fam L .block) = 0
    rw [Number.size_bot,h,sub_zero]

end Coherent
end ReturnComparison.Gaussian
