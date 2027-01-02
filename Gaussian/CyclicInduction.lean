import Gaussian.CyclicRepresentatives


noncomputable section
namespace ReturnComparison.Gaussian
namespace CyclicLift
open GeneralLinearForms.Unique GaussianFoundations NumberField Function LocalLanglandsTheory Filter
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open Parameters Spectrum WeilDescent WeilDescent.Native
open ModelCorollaries.Statement (Rep)
open scoped Classical
variable {W : Candidate} {D D' : LocalLanglandsTheory.Datum} {A B : Cpt}
  (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
  {φ : D.Z →ₜ* W.W} {n d : ℕ}
  {G : Type} [Group G] [TopologicalSpace G]


theorem at_unit (χ : positive G) : ∃ d : ℕ, χ.val 1 = d := by
  obtain ⟨n,ρ,rfl⟩ := exists_rep χ
  refine ⟨n,?_⟩
  change (ρ 1).val.trace = _
  simp

theorem atom_induction (P : positive G → Prop) (z : P 0)
    (a : ∀ x, Atom x → P x) (b : ∀ x y, P x → P y → P (x+y))
    (χ : positive G) : P χ := by
  obtain ⟨d,r⟩ := at_unit χ
  induction d using Nat.strong_induction_on generalizing χ with
  | h d ih =>
    by_cases t : χ = 0
    · exact t.symm ▸ z
    by_cases u : Atom χ
    · exact a _ u
    obtain ⟨x,y,e,hx,hy⟩ : ∃ x y, χ = x+y ∧ x ≠ 0 ∧ y ≠ 0 := by
      by_contra! n
      exact u ⟨t,fun x y v => or_iff_not_imp_left.mpr (n x y v)⟩
    obtain ⟨m,k⟩ := at_unit x
    obtain ⟨n,p⟩ := at_unit y
    have j : m+n = d := by
      rw [e] at r
      change x.val 1 + y.val 1 = _ at r
      rw [k,p,← Nat.cast_add] at r
      exact Nat.cast_injective (R := ℂ) r
    have l : m ≠ 0 := fun w => hx ((at_one_zero x).mp (by rw [k,w,Nat.cast_zero]))
    have f : n ≠ 0 := fun w => hy ((at_one_zero y).mp (by rw [p,w,Nat.cast_zero]))
    rw [e]
    exact b _ _ (ih m (by omega) _ k) (ih n (by omega) _ p)

end CyclicLift
end ReturnComparison.Gaussian
