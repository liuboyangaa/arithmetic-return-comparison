import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Finset.Image

noncomputable section
namespace ReturnComparison.Gaussian
namespace Corner
open Matrix
variable {K : Type*} [Semiring K] {m n : ℕ}

def inc (h : m ≤ n) : Fin m ↪ Fin n :=
  ⟨fun j => ⟨j.val,lt_of_lt_of_le j.isLt h⟩,fun _ _ e => Fin.ext (congrArg (Fin.val (n := n)) e)⟩

theorem inc_val (h : m ≤ n) (i : Fin m) : (inc h i).val = i.val := rfl

def pad (n : ℕ) (A : Matrix (Fin m) (Fin m) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j =>
    if p : i.val < m then if q : j.val < m then A ⟨_,p⟩ ⟨_,q⟩ else 0 else 0

theorem either_entry (A : Matrix (Fin m) (Fin m) K) (i j : Fin n) :
    pad n A i j = 0 ∨ ∃ a b, pad n A i j = A a b := by
  simp only [pad,of_apply]
  split
  · split
    · exact Or.inr ⟨_,_,rfl⟩
    exact Or.inl rfl
  exact Or.inl rfl

theorem pad_add (n : ℕ) (A B : Matrix (Fin m) (Fin m) K) :
    pad n (A + B) = pad n A + pad n B := by
  ext i j
  simp only [pad,of_apply,add_apply]
  split
  · split <;> simp
  simp

theorem pad_mul (h : m ≤ n) (A B : Matrix (Fin m) (Fin m) K) :
    pad n (A * B) = pad n A * pad n B := by
  ext i j
  have r : (pad n A * pad n B) i j = ∑ k : Fin m,
      pad n A i (inc h k) * pad n B (inc h k) j := by
    rw [mul_apply,← Finset.sum_map (Finset.univ : Finset (Fin m)) (inc h)
      (fun k => pad n A i k * pad n B k j)]
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro k _ u
    have a : ¬ k.val < m := fun e =>
      u (Finset.mem_map.mpr ⟨⟨k.val,e⟩,Finset.mem_univ _,rfl⟩)
    simp [pad,a]
  rw [r]
  by_cases p : i.val < m
  · by_cases q : j.val < m
    · simp [pad,p,q,inc_val,mul_apply]
    · simp [pad,p,q,inc_val]
  simp [pad,p]

end Corner
end ReturnComparison.Gaussian
