import Gaussian.OneSideExact

/-! The transfer of compact traces preserves simple traces and
distinguishes the trivial trace, even without density. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GeneralLinearForms.Unique GaussianFoundations NumberField Function LocalLanglandsTheory Filter
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open Parameters
open Spectrum (positive of_rep exists_rep)
open MeasureTheory
open ModelCorollaries.Statement (Rep)
open scoped Classical
variable {W : Candidate} {D D' : LocalLanglandsTheory.Datum} {A B : Cpt}
  (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
  {φ : D.Z →ₜ* W.W} {n d : ℕ}
  {G : Type} [Group G] [TopologicalSpace G]

open GeneralLinearForms.Unique (tr IrrOn)

theorem pull_trace (ρ : Rep A n) :
    pullChar (basePart S) (of_rep ρ) = 1 ↔ tr ρ = 1 := by
  constructor
  · intro t
    funext x
    change (ρ x).val.trace = 1
    have l : (ρ (basePart S (baseSection S x))).val.trace = 1 :=
      congrFun (congrArg Subtype.val t) (baseSection S x)
    rwa [base_retract] at l
  · intro h
    exact Subtype.ext (funext fun x => congrFun h (basePart S x))

theorem simple_table {e : Matching D D' baseQ} (l : Correspondence D' baseQ)
    (a : Parameters.Preserves e) (u : FiniteCharacters A)
    (ρ : Rep A n) (h : IrrOn Set.univ ρ) :
    ∃ d, ∃ σ : Rep B d, IrrOn Set.univ σ ∧ table S (tr ρ) = table T (tr σ) ∧
      (tr ρ = 1 ↔ tr σ = 1) := by
  obtain ⟨d,τ,b⟩ := exists_rep (e (of_rep (ρ.comp (basePart S))))
  have y := centering_transfer S T l a u ρ h τ b.symm
  let σ := τ.comp (baseSection T)
  have z : e (pullChar (basePart S) (of_rep ρ)) = pullChar (basePart T) (of_rep σ) := by
    refine b.symm.trans ?_
    exact Subtype.ext (funext fun x => congrArg (fun Y : Spectrum.U d => Y.val.trace) (y x))
  have m := transfer_atom e
    (inflate_atom _ _ (base_retract S) ((atom_iff ρ).mpr h))
  rw [z] at m
  refine ⟨d,σ,(atom_iff σ).mp (restrict_atom _ m),?_,?_⟩
  · have x := a (pullChar (basePart S) (of_rep ρ))
    rw [z] at x
    exact x.symm
  · rw [← pull_trace S,← pull_trace T,← z,map_eq_one_iff _ e.injective]

end WeilDescent
end ReturnComparison.Gaussian
