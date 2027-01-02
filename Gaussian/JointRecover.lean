import Gaussian.MixedEquivalence

noncomputable section
namespace ReturnComparison.Gaussian
namespace JointDiagrams
open Function Set Filter MixedMoments
open scoped Classical

variable {X A B J Y : Type} [Group X] [Group A] [Group B]
    {p : J → A → Y} {q : J → B → Y} {v : X → B}

theorem recover {a : X →* A} (i : A →* X) (r : ∀ x, a (i x) = x)
    (l : ∀ j, p j 1 = q j 1) (d : Detects q)
    (h : Exact (fun j => p j ∘ a) q v) :
    ∃ w : A →* B, (∀ j x, p j x = q j (w x)) ∧ ∀ x, v x = w (a x) := by
  have f (j) (x) : p j (a x) = q j (v x) := by simpa using h j x x x
  have k (x : X) (b : a x = 1) : v x = 1 :=
    d _ fun j => (f j x).symm.trans (by rw [b,l])
  have m (x y : X) : v (x * y) = v x * v y := by
    apply Eq.symm
    apply mul_inv_eq_one.mp
    apply d
    intro j
    rw [← h j x y (x*y)]
    simp only [comp_apply,mul_inv_cancel,map_one,l]
  let u : X →* B := ⟨⟨v,k 1 (map_one _)⟩,m⟩
  refine ⟨u.comp i,fun j x => ?_,fun x => ?_⟩
  · have b := f j (i x)
    rw [r] at b
    exact b
  · change u x = u (i (a x))
    apply mul_inv_eq_one.mp
    rw [← map_inv,← map_mul]
    exact k _ (by rw [map_mul,map_inv,r,mul_inv_cancel])

end JointDiagrams
end ReturnComparison.Gaussian
