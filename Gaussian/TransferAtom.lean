import Gaussian.CharacterAtom

/-! Indecomposability of the trace after inflation and after
transfer through a positive semiring isomorphism. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GeneralLinearForms.Unique GaussianFoundations NumberField Function LocalLanglandsTheory Filter
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open Parameters Spectrum
open ModelCorollaries.Statement (Rep)
open scoped Classical
variable {W : Candidate} {D D' : LocalLanglandsTheory.Datum} {A B : Cpt}
  (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
  {φ : D.Z →ₜ* W.W} {n d : ℕ}
  {G : Type} [Group G] [TopologicalSpace G]

variable {H : Type} [Group H] [TopologicalSpace H]

theorem pull_zero (p : G →ₜ* H) {χ : positive H} (e : pullChar p χ = 0) :
    χ = 0 := by
  apply (at_one_zero _).mp
  have t : χ.val (p 1) = 0 := (at_one_zero _).mpr e
  rwa [map_one] at t

theorem inflate_atom (p : H →ₜ* G) (s : G →ₜ* H) (r : ∀ x, p (s x) = x)
    {χ : positive G} (a : Atom χ) : Atom (pullChar p χ) := by
  have t : pullChar s (pullChar p χ) = χ := by
    apply Subtype.ext
    exact funext fun x => congrArg χ.val (r x)
  refine ⟨fun e => a.1 (pull_zero _ e),fun u v b => ?_⟩
  rw [b,map_add] at t
  exact (a.2 _ _ t.symm).imp (pull_zero s) (pull_zero s)

theorem transfer_atom (e : positive G ≃+* positive H) {χ : positive G} (a : Atom χ) :
    Atom (e χ) := by
  refine ⟨(map_ne_zero_iff _ e.injective).mpr a.1,fun u v b => ?_⟩
  have z : χ = e.symm u + e.symm v := by rw [← map_add,← b,e.symm_apply_apply]
  exact (a.2 _ _ z).imp (map_eq_zero_iff _ e.symm.injective).mp
    (map_eq_zero_iff _ e.symm.injective).mp

theorem restrict_atom (p : G →ₜ* H) {χ : positive H} (a : Atom (pullChar p χ)) :
    Atom χ := by
  refine ⟨fun b => a.1 (by rw [b,map_zero]),fun u v b => ?_⟩
  exact (a.2 _ _ (show _ = pullChar p u + pullChar p v by rw [b,map_add])).imp
    (pull_zero p) (pull_zero p)

end WeilDescent
end ReturnComparison.Gaussian
