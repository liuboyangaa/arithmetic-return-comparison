import Gaussian.ManyCopies
import Mathlib.Algebra.Order.Archimedean.Real.Basic

noncomputable section
namespace ReturnComparison.Gaussian
namespace Rigid
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CategoryTheory.Preadditive Arithmetic
universe u v u' v'
variable {C : Type u} [Category.{v} C] [Abelian C] {U V X Y Z : C}

theorem capacity {r : C → ℝ} (a : Arithmetic.Additive r) (l : ∀ T, 0 ≤ r T)
    (b : Division U) (c : Division V) (p : ¬ Nonempty (U ≅ V)) (n : ℕ)
    (e : copies U n ⊞ X ≅ copies V n ⊞ Y) : ((n:ℝ)+1) * r U ≤ r Y := by
  let f := biprod.inl ≫ e.hom
  let g := e.inv ≫ biprod.fst
  have t : (f ≫ biprod.fst) ≫ (biprod.inl ≫ g) = 0 := through_many b c p _ _ _ _
  have q := congrArg (fun h => f ≫ h ≫ g) (biprod.total (X := copies V n) (Y := Y))
  have z : f ≫ g = 𝟙 (copies U n) := by simp [f,g]
  simp only [Category.assoc] at t
  simp only [add_comp,comp_add,Category.assoc,Category.id_comp,t,zero_add,z] at q
  have m : (f ≫ biprod.snd) ≫ (biprod.inr ≫ g) = 𝟙 (copies U n) := by rw [Category.assoc,q]
  have : Mono (f ≫ biprod.snd) := mono_of_mono_fac m
  rw [← count a,Serre.mono_value (f ≫ biprod.snd) a]
  exact le_add_of_nonneg_right (l _)

theorem enough (x y u v : ℝ) (p : 0 < u) (q : 0 < v) :
    ∃ n : ℕ, y < ((n:ℝ)+1) * u ∧ x < ((n:ℝ)+1) * v := by
  obtain ⟨n,h⟩ := exists_nat_gt (max (y / u) (x / v))
  have t := max_lt_iff.mp (lt_trans h (lt_add_one _))
  exact ⟨n,(div_lt_iff₀ p).mp t.1,(div_lt_iff₀ q).mp t.2⟩

theorem compare_sizes {r : C → ℝ} (a : Arithmetic.Additive r) (l : ∀ T, 0 ≤ r T)
    (b : Division U) (c : Division V) (n : ℕ)
    (h : r Y < ((n:ℝ)+1) * r U ∨ r X < ((n:ℝ)+1) * r V)
    (e : copies U n ⊞ X ≅ copies V n ⊞ Y) : Nonempty (U ≅ V) ∧ Nonempty (X ≅ Y) := by
  suffices ∀ n, Nonempty (U ≅ V) → Nonempty (copies U n ≅ copies V n) by
    have q : Nonempty (U ≅ V) := by
      by_contra p
      rcases h with k|k
      · exact k.not_ge (capacity a l b c p n e)
      · exact k.not_ge (capacity a l c b (fun t => p ⟨t.some.symm⟩) n e.symm)
    exact ⟨q,cancel_copies b n (e ≪≫ biprod.mapIso (this n q).some.symm (Iso.refl Y))⟩
  intro k q
  induction k with
  | zero => exact q
  | succ k ih => exact ⟨biprod.mapIso q.some ih.some⟩

end Rigid
end ReturnComparison.Gaussian
