import Gaussian.PackedPair

/-! The operators are available away from *any* prescribed
countable support in every original World. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Lin.Sub
open GaussianFoundations.Lin.Map
open Function Set
namespace MatrixObstruction
variable {L : Lin} {S : Set Site} {ι : Type} [Finite ι]
    {Φ : L.Sub (Two ⊕ Unit)} {Q : L.Sub Unit}
    {x : Two → L.M} {y : Unit → L.M}

variable [World L] {a b : Op L} {X Y : L.Sub ι} {D : ι → L.Div}

theorem neutral_pair (L : Lin) [World L] (c : S.Countable) :
    ∃ f g : Op L, Neutral f.graph ∧ Neutral g.graph ∧
      On Sᶜ f.graph ∧ On Sᶜ g.graph ∧ bracket f g * bracket f g = -1 := by
  obtain ⟨P,h,d,v⟩ := World.exists_packing (L := L) Two
  obtain ⟨σ,m⟩ := exists_on_compl c P
  obtain ⟨f,g,k,l⟩ := packed_pair (h.perm σ).packs
  have n := k (P := Neutral) (by simpa using (show Neutral P from ⟨d,v⟩))
  exact ⟨f,g,n.1,n.2,(k m).1,(k m).2,l⟩

end MatrixObstruction

end ReturnComparison.Gaussian
