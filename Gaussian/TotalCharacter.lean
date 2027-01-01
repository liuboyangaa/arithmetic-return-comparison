import Gaussian.FiniteInduction

/-! The twisted sum really is a finite-dimensional continuous unitary
character. The ambient group need not be compact. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GeneralLinearForms.Unique GaussianFoundations Function Set Filter Topology
open LocalLanglandsTheory
open scoped Classical
namespace Twisted
variable {Z Γ : Type} [Group Z] [TopologicalSpace Z]
    [Group Γ] [TopologicalSpace Γ] {H : Subgroup Z} {V : Subgroup Γ}
    {f g : Z → ℂ} {x y : Z}
variable {B : Subgroup GQ} {γ : Z →ₜ* GQ}
variable [Fintype (Z ⧸ H)]

theorem total_repr [IsTopologicalGroup Z] (o : IsOpen (H : Set Z))
    (h : ∀ z, z ∈ H ↔ γ z ∈ B) {ψ : GQ → ℂ} (l : Line B ψ)
    (t : IsCharacterOn₂ H f) : IsUnitaryRepCharacter (total H γ ψ f) := by
  have r : IsCharacterOn₂ H ((ψ ∘ γ) * f) := OpsP.mul (l.pull γ h).char t
  have e : total H γ ψ f = ind H ((ψ ∘ γ) * f) := by
    funext z
    rw [ind,finsum_eq_sum_of_fintype,total]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [branch,clipped,ite_mul]
  rw [e]
  exact finite_induction o r

omit [Fintype (Z ⧸ H)] in
theorem character_continuous (o : IsOpen (H : Set Z)) (h : IsCharacterOn₂ H f)
    [IsTopologicalGroup Z] (k : ∀ x, x ∉ H → f x = 0) : Continuous f := by
  obtain ⟨n,ρ,e⟩ := h
  refine ((OpsP.continuous_ex ρ o).matrix_trace).congr fun x => ?_
  by_cases m : x ∈ H
  · rw [OpsP.ex_of ρ m]
    exact congrFun e ⟨_,m⟩
  · rw [OpsP.ex_of_not ρ m,k x m,Matrix.trace_zero]

end Twisted
end ReturnComparison.Gaussian
