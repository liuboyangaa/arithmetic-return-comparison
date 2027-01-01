import Gaussian.AwayActions

/-! Endomorphisms preserving flags of subspaces. We allow arbitrary
separable subsets in the intrinsic metric and independent twists. -/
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

variable {F : Set (L.Sub ι)}

def keep (D : ι → L.Div) (F : Set (L.Sub ι)) : Subring (L.Map ι ι) where
  carrier := {f | f.Mor D D ∧ ∀ X ∈ F, ∀ v ∈ X, f v ∈ X}
  mul_mem' := by
    intro f g h k
    exact ⟨h.1.mul k.1, fun X m v a => by simpa using h.2 X m _ (k.2 X m v a)⟩
  add_mem' := by
    intro f g h k
    exact ⟨h.1.add k.1, fun X m v a => by simpa using add_mem (h.2 X m v a) (k.2 X m v a)⟩
  one_mem' := ⟨Mor.one (fun _ => le_rfl),fun X m v a => by simpa⟩
  zero_mem' := ⟨Mor.zero,fun X m v _ => by simp⟩
  neg_mem' := by
    intro f h
    exact ⟨h.1.neg,fun X m v a => by simpa using neg_mem (h.2 X m v a)⟩

def HasBlock (R : Type*) [Ring R] : Prop :=
  ∃ f g : R, (f*g-g*f)*(f*g-g*f) = -1

theorem block (D : ι → L.Div) (h : TopologicalSpace.IsSeparable F) :
    HasBlock (keep D F) := by
  obtain ⟨S,c,r⟩ := exists_on_of_separable h
  obtain ⟨a,b,e,i,m⟩ := away L c
  refine ⟨⟨diagonal ι a,(i ι D).1,fun X n v k => (m _ X (r X n) v k).1⟩,
    ⟨diagonal ι b,(i ι D).2,fun X n v k => (m _ X (r X n) v k).2⟩,?_⟩
  exact Subtype.ext (bracket_diagonal ι a b e)

end MatrixObstruction
end ReturnComparison.Gaussian
