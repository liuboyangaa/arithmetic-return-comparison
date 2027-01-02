import Gaussian.CoherentBlock

noncomputable section
namespace ReturnComparison.Gaussian
namespace Coherent
open GaussianFoundations GaussianFoundations.Converse GaussianFoundations.Lin.Sub
open CategoryTheory CategoryTheory.MonoidalCategory GaussianFoundations.Statement GaussianFoundations.Sheaf
variable {L : Lin} [World L] [Sheaves L]

theorem block_le (b : Block) (X Y : Fam L .block) :
    X.at b ≤ Y.at b ↔ X ≤ Y := by
  rw [Fam.at,Fam.at,reindex_le_reindex,Fam.le_iff]
  refine ⟨fun h T => ?_,fun h => h _⟩
  by_cases l : (single b).card = T.card
  · obtain ⟨g,m⟩ := Grade.exists_move l
    rw [X.fib_move m,Y.fib_move m,reindex_le_reindex,move_le_move]
    exact h
  · intro x _
    have e : x = 0 := funext fun i => False.elim (l (by
      simpa [single,Grade.card] using congrArg Multiset.card i.2))
    rw [e]
    exact zero_mem _

theorem evaluate_le (b : Block) {X Y : Subobject (BlockObj L)} :
    evaluate b X ≤ evaluate b Y ↔ X ≤ Y :=
  (block_le b _ _).trans sub_le_iff

theorem supported (b : Block) (X : Subobject (BlockObj L)) :
    Lies (.range b) (evaluate b X) := by
  have e : sites (single b).1 = Set.range b := by ext; simp [single,sites]
  rw [← e]
  exact Class.reindex _ (Fam.lies _ _)

def coordinate (b : Block) (L : Lin) [World L] [Sheaves L] :
    Subobject (BlockObj L) ≃o {I : L.Sheaf Unit // Lies (.range b) I} :=
  OrderIso.ofSurjective
    (OrderEmbedding.ofMapLEIff (fun X => ⟨evaluate b X, supported b X⟩) (by
      intro X Y; exact evaluate_le b))
    (by rintro ⟨I,h⟩; obtain ⟨Y,y⟩ := realizes h;exact ⟨Y,Subtype.ext y⟩)

end Coherent
end ReturnComparison.Gaussian
