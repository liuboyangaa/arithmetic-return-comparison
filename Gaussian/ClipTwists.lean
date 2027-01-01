import Gaussian.RankOneTwists

/-! Extend by zero so that a weight is harmless away from the subgroup. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GeneralLinearForms.Unique GaussianFoundations Function Set Filter Topology
open LocalLanglandsTheory
open scoped Classical
namespace Twisted
variable {Z Γ : Type} [Group Z] [TopologicalSpace Z]
    [Group Γ] [TopologicalSpace Γ] {H : Subgroup Z} {V : Subgroup Γ}
    {f g : Z → ℂ} {x y : Z}

def clipped (H : Subgroup Z) (f : Z → ℂ) (x : Z) : ℂ :=
  if x ∈ H then f x else 0

omit [TopologicalSpace Z] in
theorem clipped_on (m : x ∈ H) : clipped H f x = f x := ite_eq_left m

theorem Line.bound (l : Line H f) (x : Z) : ‖clipped H f x‖ ≤ 1 := by
  unfold clipped
  split_ifs with h
  · exact (l.norm h).le
  · simp

theorem Line.translate (l : Line H f) (m : x ∈ H) (y : Z) :
    clipped H f (x*y) = f x * clipped H f y := by
  by_cases k : y ∈ H
  · rw [clipped_on (H.mul_mem m k),clipped_on k,l.mul m k]
  · simp [clipped,H.mul_mem_cancel_left m,k]

theorem Line.pull {ψ : Γ → ℂ} (l : Line V ψ) (γ : Z →ₜ* Γ) (h : ∀ x, x ∈ H ↔ γ x ∈ V) :
    Line H (ψ ∘ γ) := by
  obtain ⟨n,ρ,t⟩ := l.char
  let u : H →ₜ* V := ⟨(γ.toMonoidHom.comp H.subtype).codRestrict V
    (fun z => (h _).mp z.property),(γ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  exact ⟨⟨n,ρ.comp u,funext fun x => congrFun t (u x)⟩,by simp [l.unit]⟩

end Twisted
end ReturnComparison.Gaussian
