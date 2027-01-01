import Gaussian.FreshOperators
import Gaussian.DiagonalAction

/-! Actual integral endomorphisms preserving an arbitrary family of
cuts. They may also be required to preserve auxiliary relations. -/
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

variable {R : Type*} [Ring R]

omit [World L] in
theorem bracket_diagonal (ι : Type) [Finite ι] (a b : Op L)
    (e : bracket a b * bracket a b = -1) :
    bracket (diagonal ι a) (diagonal ι b) * bracket (diagonal ι a) (diagonal ι b) = -1 := by
  have map (u v : Op L) : diagonal ι (u*v) = diagonal ι u * diagonal ι v := by
    ext x i
    simp
  have k : bracket (diagonal ι a) (diagonal ι b) = diagonal ι (bracket a b) := by
    unfold bracket
    rw [← map,← map]
    ext x i
    simp
  rw [k,← map,e]
  ext x i
  simp

theorem away (L : Lin) [World L] (c : S.Countable) :
    ∃ a b : Op L, bracket a b * bracket a b = -1 ∧
      (∀ (ι : Type) [Finite ι] (D : ι → L.Div),
        (diagonal ι a).Mor D D ∧ (diagonal ι b).Mor D D) ∧
      ∀ (ι : Type) [Finite ι] (X : L.Sub ι), On S X → ∀ v ∈ X,
        diagonal ι a v ∈ X ∧ diagonal ι b v ∈ X := by
  obtain ⟨a,b,n,m,o,r,e⟩ := neutral_pair L c
  exact ⟨a,b,e,fun _ _ D => ⟨diagonal_integral n D,diagonal_integral m D⟩,
    fun _ _ _ k _ l => ⟨diagonal_preserves (On.indep_compl k o).symm l,
      diagonal_preserves (On.indep_compl k r).symm l⟩⟩

end MatrixObstruction

end ReturnComparison.Gaussian
