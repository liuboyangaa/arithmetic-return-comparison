import Gaussian.SimpleOccurrences
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

noncomputable section
namespace ReturnComparison.Gaussian
namespace Counted
open CategoryTheory CategoryTheory.Limits
universe u v w
variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type w} {X W S : C}
variable {r : C → ℝ} {d : C → D} {a : ℝ}

/-- Values of an arbitrary isomorphism invariant on simple subquotients
of rank at least a given positive threshold. -/
def spectrum (r : C → ℝ) (d : C → D) (a : ℝ) (X : C) : Set D :=
  {y | ∃ S, Simple S ∧ Occurs X S ∧ a ≤ r S ∧ d S = y}

theorem cut [Simple S] (h : ∀ {U V}, (U ≅ V) → d U = d V)
    (i : W ⟶ X) [Mono i] (p : W ⟶ S) :
    spectrum r d a X ⊆ insert (d S)
      (spectrum r d a (kernel p) ∪ spectrum r d a (cokernel i)) := by
  rintro y ⟨T,s,m,t,rfl⟩
  rcases split_mono i m with b|b
  · rcases split_kernel p b with c|c
    · exact Set.mem_insert_of_mem _ (Or.inl ⟨T,s,c,t,rfl⟩)
    · exact Set.mem_insert_iff.mpr (Or.inl (h (simple_iso c).some.symm))
  · exact Set.mem_insert_of_mem _ (Or.inr ⟨T,s,b,t,rfl⟩)

theorem finite_below (g : Arithmetic.Additive r) (q : ∀ U, 0 ≤ r U)
    (h : ∀ {U V}, (U ≅ V) → d U = d V) (n : ℕ) :
    ∀ X, r X < n * a → (spectrum r d a X).Finite := by
  induction n with
  | zero =>
    intro X l
    simp only [Nat.cast_zero,zero_mul] at l
    exact ((q X).not_gt l).elim
  | succ n ih =>
    intro X l
    rw [Nat.cast_succ,add_mul,one_mul] at l
    rcases (spectrum r d a X).eq_empty_or_nonempty with e|⟨_,S,s,⟨W,i,p,m,b⟩,t,_⟩
    · rw [e]
      exact Set.finite_empty
    have u := Serre.mono_value i g
    have v := Serre.epi_value p g
    have k := ih (kernel p) (by linarith [q (cokernel i)])
    have c := ih (cokernel i) (by linarith [q (kernel p)])
    exact ((k.union c).insert (d S)).subset (cut h i p)

theorem finite_spectrum (g : Arithmetic.Additive r) (q : ∀ U, 0 ≤ r U)
    (h : ∀ {U V}, (U ≅ V) → d U = d V) (ha : 0 < a) (X : C) :
    (spectrum r d a X).Finite := by
  obtain ⟨n,k⟩ := exists_nat_gt (r X / a)
  exact finite_below g q h n X ((div_lt_iff₀ ha).mp k)

end Counted
end ReturnComparison.Gaussian
