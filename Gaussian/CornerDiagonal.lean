import Gaussian.CornerMatrices

noncomputable section
namespace ReturnComparison.Gaussian
namespace Corner
open Matrix
variable {K : Type*} [Semiring K] {m n : ℕ}

def projector (K : Type*) [Semiring K] (s : Finset (Fin m)) : Matrix (Fin m) (Fin m) K :=
  diagonal fun i => if i ∈ s then 1 else 0

theorem full : projector K (Finset.univ : Finset (Fin m)) = 1 := by
  ext i j
  by_cases e : i = j <;> simp [projector,Matrix.one_apply,e]

theorem pad_projector (h : m ≤ n) (s : Finset (Fin m)) :
    pad n (projector K s) = projector K (s.map (inc h)) := by
  ext i j
  by_cases d : i = j
  · subst j
    by_cases p : i.val < m
    · have k : i ∈ s.map (inc h) ↔ (⟨_,p⟩ : Fin m) ∈ s := by
        have e : inc h ⟨_,p⟩ = i := rfl
        nth_rw 1 [← e]
        exact Finset.mem_map' _
      simp [pad,projector,p,k,-Finset.mem_map]
    · have k : i ∉ s.map (inc h) := by
        intro l
        obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp l
        exact p b.isLt
      simp [pad,projector,p,k,-Finset.mem_map]
  · have e {p : i.val < m} {q : j.val < m} :
        (⟨_,p⟩ : Fin m) ≠ ⟨_,q⟩ := fun z =>
      d (Fin.ext (congrArg (Fin.val (n := m)) z))
    simp [pad,projector,d,e]

theorem pad_scalar (m n : ℕ) (x : K) :
    pad n (x • (1 : Matrix (Fin m) (Fin m) K)) =
      x • pad n (1 : Matrix (Fin m) (Fin m) K) := by
  ext i j
  simp only [pad,Matrix.of_apply,Matrix.smul_apply]
  split
  · split <;> simp
  simp

end Corner
end ReturnComparison.Gaussian
