import Gaussian.PackedAction

/-! A pair with invertible additive commutator. No divisibility,
rank invariant, chosen site or strengthened base is needed. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Lin.Sub
open GaussianFoundations.Lin.Map
open Function Set
namespace MatrixObstruction
variable {L : Lin} {S : Set Site} {ι : Type} [Finite ι]
    {Φ : L.Sub (Two ⊕ Unit)} {Q : L.Sub Unit}
    {x : Two → L.M} {y : Unit → L.M}

def takeFirst : Mat Two Two := .pair .fst 0

def switchTwo : Mat Two Two := .pair .snd .fst

theorem first_acts (Q : L.Sub Unit) : Acts takeFirst Q := by
  intro x m
  simp only [Lin.Sub.mem_pow] at *
  rintro (i|i)
  · simpa [takeFirst] using m (.inl i)
  · simp [takeFirst]

theorem switch_acts (Q : L.Sub Unit) : Acts switchTwo Q := by
  intro x m
  simp only [Lin.Sub.mem_pow] at *
  rintro (i|i)
  · simpa [switchTwo] using m (.inr i)
  · simpa [switchTwo] using m (.inl i)

def bracket {R : Type} [Ring R] (a b : R) := a*b - b*a

theorem mat_rotation (x : Two → L.M) :
    let t := fun v : Two → L.M =>
      takeFirst.app (switchTwo.app v) - switchTwo.app (takeFirst.app v)
    t (t x) = -x := by
  ext (i|i) <;> simp [takeFirst,switchTwo]

end MatrixObstruction

end ReturnComparison.Gaussian
