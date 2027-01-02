import Gaussian.GradeProduct
import Gaussian.SmallRank

noncomputable section
namespace ReturnComparison.Gaussian
namespace Profile
open GaussianFoundations GaussianFoundations.Converse GaussianFoundations.Lin.Sub
open CategoryTheory CategoryTheory.MonoidalCategory GaussianFoundations.Statement GaussianFoundations.Sheaf
variable {L : Lin} [World L] [Sheaves L]
open Shape (Map)
variable {s t u : Shape} {E F : Obj L} {T : Grade}

theorem split_card (d : Split T) : d.1.card + d.2.card = T.card := by
  simpa [Grade.card] using congrArg Multiset.card d.add

theorem shift (h : rank E < 1) (D : Obj L) {n : ℕ}
    (g : ∀ U : Grade, U.card < n → mass U F = 0)
    (a : T.card < n+1) : mass T ((E ⊗ D) ⊗ F) = 0 := by
  apply tensor_zero
  intro d
  have w := split_card d
  by_cases b : d.2.card < n
  · exact Or.inr (g _ b)
  left
  apply tensor_zero
  intro j
  have v := split_card j
  exact Or.inl (small h (by omega))

theorem disappears (h : rank E < 1) (P D : ℕ → Obj L)
    (u : ∀ j, Nonempty (P j ≅ (E ⊗ D j) ⊗ P (j+1))) (n j : ℕ) :
    ∀ T : Grade, T.card < n → mass T (P j) = 0 := by
  induction n generalizing j with
  | zero => intro T a;exact (Nat.not_lt_zero _ a).elim
  | succ n ih =>
    intro T a
    obtain ⟨p⟩ := u j
    rw [invariant T p]
    exact shift h _ (ih (j+1)) a

theorem threshold (P D : ℕ → Obj L)
    (u : ∀ j, Nonempty (P j ≅ (E ⊗ D j) ⊗ P (j+1)))
    (r : rank (P 0) ≠ 0) : 1 ≤ rank E := by
  by_contra! t
  exact r (rank_vanish (disappears t P D u (P 0).shape.bound 0))

end Profile
end ReturnComparison.Gaussian
