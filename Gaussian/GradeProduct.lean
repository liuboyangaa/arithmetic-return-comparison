import Gaussian.GradeRank

noncomputable section
namespace ReturnComparison.Gaussian
namespace Profile
open GaussianFoundations GaussianFoundations.Converse GaussianFoundations.Lin.Sub
open CategoryTheory CategoryTheory.MonoidalCategory GaussianFoundations.Statement GaussianFoundations.Sheaf
variable {L : Lin} [World L] [Sheaves L]
open Shape (Map)
variable {s t u : Shape} {E F : Obj L} {T : Grade}

/-- In a fiber where one factor has zero rank, this term of the
bottom family already has the full rank of the corresponding top. -/
theorem split_full (d : Split T) (h : mass d.1 E = 0 ∨ mass d.2 F = 0) :
    rk (sat (E.top.fib d.1 ⊠ F.top.fib d.2)) ≤
      rk (sat (E.bot.fib d.1 ⊠ F.top.fib d.2 ⊔ E.top.fib d.1 ⊠ F.bot.fib d.2)) := by
  unfold mass sizeAt at h
  simp only [sub_eq_zero, rank_of_eq_rk_sat] at h
  rcases h with p|p
  · apply le_trans _ (rk_mono (sat.mono le_sup_left))
    rw [rk_product (E.top.apart F.top d),rk_product (E.bot.apart F.top d),p]
  · apply le_trans _ (rk_mono (sat.mono le_sup_right))
    rw [rk_product (E.top.apart F.top d),rk_product (E.top.apart F.bot d),p]

theorem tensor_zero (h : ∀ d : Split T, mass d.1 E = 0 ∨ mass d.2 F = 0) :
    mass T (E ⊗ F) = 0 := by
  refine le_antisymm (sub_nonpos.mpr ?_) (nonneg _ _)
  change rk (sat ((E.top.prod F.top).fib T)) ≤ rk (sat ((E.tensor F).bot.fib T))
  rw [fib_tensor,Fam.fib_prod,Lax.map_reindex,Lax.map_reindex,rk_reindex,rk_reindex,
    Lax.map_sigma,Lax.map_sigma,rk_sigma,rk_sigma]
  exact Finset.sum_le_sum fun d _ => split_full d (h d)

theorem tensor_lower (E F : Obj L) : rank E * rank F ≤ rank (E ⊗ F) := by
  have l := le_inf (Fam.prod_mono (le_refl E.bot) F.le)
    (Fam.prod_mono E.le (le_refl F.bot))
  have t := rnk.size_mono (fun T => monotone (T := T) l)
  have w := (size_modular (E.bot.prod F.top) (E.top.prod F.bot)).1
  change rank E * rank F ≤ rnk.size (E.top.prod F.top) -
    rnk.size (E.bot.prod F.top ⊔ E.top.prod F.bot)
  simp only [rank_def,rank_size_prod] at t w ⊢
  nlinarith

end Profile
end ReturnComparison.Gaussian
