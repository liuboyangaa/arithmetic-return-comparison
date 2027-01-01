import Gaussian.KummerTwists
import Gaussian.ClipTwists

/-! Pull the Kummer twist back to the group. The neighbourhood may
be chosen after all the character functions have been fixed. -/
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

def base (H : Subgroup Z) : Z ⧸ H := QuotientGroup.mk 1

omit [TopologicalSpace Z] in
theorem out_iff (c : Z ⧸ H) : c.out ∈ H ↔ c = base H := by
  have d : base H = c ↔ c.out ∈ H := by
    nth_rw 1 [← c.out_eq]
    rw [base,QuotientGroup.eq]
    simp
  exact d.symm.trans eq_comm

def branch (c : Z ⧸ H) (x : Z) := c.out⁻¹ * x * c.out

def Detects (H : Subgroup Z) (B : Subgroup GQ) (γ : Z →ₜ* GQ) : Prop :=
  ∀ W ∈ 𝓝 (1 : Z), ∃ (ψ : GQ → ℂ) (v : Z), Line B ψ ∧ v ∈ W ∧
    ∀ c : Z ⧸ H, branch c v ∈ H ∧
      ψ (γ (branch c v)) = if c = base H then -1 else 1

theorem detects (o : IsOpen (B : Set GQ)) (t : IsOpenMap γ)
    (h : ∀ z, z ∈ H ↔ γ z ∈ B) : Detects H B γ := by
  intro W u
  have a : γ '' W ∈ 𝓝 1 := by simpa using t.image_mem_nhds u
  obtain ⟨ψ,_,l,⟨v,r,rfl⟩,m⟩ := small o a
  refine ⟨ψ,v,l,r,fun c => ?_⟩
  rw [h,branch,map_mul,map_mul,map_inv]
  simpa only [← h, out_iff] using m (γ c.out)

end Twisted
end ReturnComparison.Gaussian
