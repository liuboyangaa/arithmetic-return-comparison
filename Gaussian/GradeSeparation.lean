import Gaussian.CoherentBlock

noncomputable section
namespace ReturnComparison.Gaussian
namespace Coherent
open GaussianFoundations GaussianFoundations.Converse GaussianFoundations.Lin.Sub
open CategoryTheory CategoryTheory.MonoidalCategory GaussianFoundations.Statement GaussianFoundations.Sheaf
variable {L : Lin} [World L] [Sheaves L]
variable {E F : Obj L} {k : ℕ}

/-- Only the shape is tested. This is an auxiliary bound, not
claimed to be invariant under presentation. -/
def Above (F : Obj L) (k : ℕ) : Prop := ∀ i : F.shape, k ≤ (F.shape.supp i).card

theorem block_shift (h : Above F k) : Above (BlockObj L ⊗ F) (k+1) := by
  change ∀ i : (Shape.block.prod F.shape), k+1 ≤ ((Shape.block.prod F.shape).supp i).card
  intro i
  simpa [Nat.add_comm] using Nat.add_le_add_right (h i.2) 1

theorem separated_hom (l : E.shape.bound ≤ k) (h : Above F k) (f : E ⟶ F) : f = 0 := by
  apply Converse.Arrow.ext
  intro x m
  obtain ⟨y,r⟩ := f.total m
  refine ⟨0,?_,zero_rel m⟩
  obtain ⟨G,d⟩ := f.defn
  have a := (d (Converse.join x y)).mpr r
  apply (d (Converse.join x (0 : Vec L F.shape))).mp
  intro T
  by_cases p : T.card < k
  · have e : Converse.join x (0 : Vec L F.shape) T = Converse.join x y T := by
      funext i
      rcases i with ⟨i|j,b⟩
      · rfl
      · have u : F.shape.supp j = T.1 := b
        have v := h j
        rw [u] at v
        exact (p.not_ge v).elim
    rw [e]
    exact a T
  · have e : Converse.join x (0 : Vec L F.shape) T = 0 := by
      funext i
      rcases i with ⟨i|j,b⟩
      · exact (E.shape.isEmpty (T := T) (l.trans (le_of_not_gt p))).elim ⟨i,b⟩
      · rfl
    rw [e]
    exact zero_mem _

end Coherent
end ReturnComparison.Gaussian
