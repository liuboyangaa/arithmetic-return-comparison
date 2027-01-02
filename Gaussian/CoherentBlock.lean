import Gaussian.CoherentUnit

noncomputable section
namespace ReturnComparison.Gaussian
namespace Coherent
open GaussianFoundations GaussianFoundations.Converse GaussianFoundations.Lin.Sub
open CategoryTheory CategoryTheory.MonoidalCategory GaussianFoundations.Statement GaussianFoundations.Sheaf
variable {L : Lin} [World L] [Sheaves L]

abbrev BlockObj (L : Lin) [World L] [Sheaves L] := free L .block

def evaluate (b : Block) (Y : Subobject (BlockObj L)) : L.Sheaf Unit := (sub Y).at b

theorem values (b : Block) (Y : Subobject (BlockObj L)) :
    rank (Y : Obj L) = rk (sat (evaluate b Y)) ∧
      degree (Y : Obj L) = -height (evaluate b Y) := by
  rw [rank_sub,degree_sub,show (BlockObj L).bot = ⊥ from rfl,
    Number.size_bot,Number.size_bot,sub_zero,zero_sub,size_block rnk b,size_block hgt b]
  exact ⟨rfl,rfl⟩

theorem realizes {b : Block} {I : L.Sheaf Unit} (h : Lies (.range b) I) :
    ∃ Y : Subobject (BlockObj L), evaluate b Y = I := by
  obtain ⟨X,x⟩ := exists_at h
  obtain ⟨Y,y⟩ := exists_subobject (E := BlockObj L) (X := X) bot_le le_top
  exact ⟨Y,by rw [evaluate,y];exact x⟩

theorem actual {Q : L.Sub Unit} (n : Neutral Q) :
    ∃ Y : Subobject (BlockObj L), rank (Y : Obj L) = rk Q ∧ degree (Y : Obj L) = 0 := by
  obtain ⟨S,h,o⟩ := Site.exists_large (eventually_on Q)
  obtain ⟨b,e⟩ := exists_block h
  obtain ⟨Y,y⟩ := realizes (b := b) (lies_sheaf (On.mono o e))
  have v := values b Y
  rw [y,sat_sheaf n.1,height_neutral n,neg_zero] at v
  exact ⟨Y,v⟩

end Coherent
end ReturnComparison.Gaussian
