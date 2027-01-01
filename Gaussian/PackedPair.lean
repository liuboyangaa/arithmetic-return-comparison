import Gaussian.SlotMatrices

/-! Moving one packing outside a prescribed countable set gives two
neutral endomorphisms with a unit for a commutator. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Lin.Sub
open GaussianFoundations.Lin.Map
open Function Set
namespace MatrixObstruction
variable {L : Lin} {S : Set Site} {ι : Type} [Finite ι]
    {Φ : L.Sub (Two ⊕ Unit)} {Q : L.Sub Unit}
    {x : Two → L.M} {y : Unit → L.M}

theorem packed_pair (h : Packs Φ Q) :
    ∃ f g : Op L, (∀ {P : Class L}, P Φ → P f.graph ∧ P g.graph) ∧
      bracket f g * bracket f g = -1 := by
  obtain ⟨f,l,r⟩ := packed_action h (first_acts Q)
  obtain ⟨g,m,s⟩ := packed_action h (switch_acts Q)
  let t := fun v : Two → L.M =>
    takeFirst.app (switchTwo.app v) - switchTwo.app (takeFirst.app v)
  have a (v w) (e : Φ.Rel v w) : Φ.Rel (t v) (bracket f g w) :=
    (r _ _ (s _ _ e)).sub (s _ _ (r _ _ e))
  refine ⟨f,g,fun n => ⟨l n,m n⟩,Lin.Map.ext fun z => ?_⟩
  obtain ⟨v,e⟩ := h.target z
  have d := a _ _ (a _ _ e)
  rw [show t (t v) = -v from mat_rotation v] at d
  have b : Φ.Rel (-v) (-z) := (show Φ.Rel v z from e).neg
  exact (h.eq_iff d b).mp rfl

end MatrixObstruction

end ReturnComparison.Gaussian
