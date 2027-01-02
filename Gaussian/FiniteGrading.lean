import Gaussian.GradeSeparation
import Gaussian.TensorTowers

noncomputable section
namespace ReturnComparison.Gaussian
namespace Coherent
open GaussianFoundations GaussianFoundations.Converse GaussianFoundations.Lin.Sub
open CategoryTheory CategoryTheory.MonoidalCategory GaussianFoundations.Statement GaussianFoundations.Sheaf
variable {L : Lin} [World L] [Sheaves L]
variable {E F : Obj L} {k : ℕ}

theorem above_tensor {a b : ℕ} (e : Above E a) (f : Above F b) :
    Above (E ⊗ F) (a+b) := by
  change ∀ i : E.shape.prod F.shape, a+b ≤ ((E.shape.prod F.shape).supp i).card
  intro i
  rw [Shape.supp,Multiset.card_add]
  exact Nat.add_le_add (e i.1) (f i.2)

theorem high_presentation {A : Obj L} (g : Above A 1) (P D : ℕ → Obj L)
    (d : ∀ j, Nonempty (P j ≅ (A ⊗ D j) ⊗ P (j+1))) (n j : ℕ) :
    ∃ W, Above W n ∧ Nonempty (P j ≅ W) := by
  induction n generalizing j with
  | zero => exact ⟨P j,fun _ => Nat.zero_le _,⟨Iso.refl _⟩⟩
  | succ n ih =>
    obtain ⟨W,w,⟨e⟩⟩ := ih (j+1)
    obtain ⟨p⟩ := d j
    refine ⟨(A ⊗ D j) ⊗ W,?_,⟨p ≪≫ (Iso.refl _ ⊗ᵢ e)⟩⟩
    rw [Nat.add_comm n 1]
    exact above_tensor (above_tensor g (fun _ => Nat.zero_le _)) w

theorem finite_grading (h : Above E 1) : ¬ Factor.DivisibleBy E := by
  rintro ⟨P,D,n,d⟩
  obtain ⟨W,w,⟨e⟩⟩ := high_presentation h P D d (P 0).shape.bound 0
  apply n
  rw [← e.hom_inv_id,separated_hom le_rfl w e.hom,CategoryTheory.Limits.zero_comp]

theorem block_finite (L : Lin) [World L] [Sheaves L] :
    ¬ Factor.DivisibleBy (BlockObj L) := by
  apply finite_grading
  change ∀ b : Block, 1 ≤ (Shape.block.supp b).card
  simp

end Coherent
end ReturnComparison.Gaussian
