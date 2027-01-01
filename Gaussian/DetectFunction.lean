import Gaussian.IsolateTerm

/-! A continuous function on an open fibre subgroup is determined by
the induced sums of its Galois twists. No centralizer hypothesis. -/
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

def total (H : Subgroup Z) [Fintype (Z ⧸ H)]
    (γ : Z →ₜ* GQ) (ψ : GQ → ℂ) (f : Z → ℂ) (x : Z) :=
  ∑ i : Z ⧸ H, clipped H (ψ ∘ γ) (branch i x) * f (branch i x)

omit [TopologicalSpace Z] [Fintype (Z ⧸ H)] in
theorem branch_mul (i : Z ⧸ H) (x y : Z) : branch i (x*y) = branch i x * branch i y := by
  unfold branch
  group

theorem estimate (h : ∀ z, z ∈ H ↔ γ z ∈ B) (l : Detects H B γ)
    (n : ∀ ψ, Line B ψ → ∀ z, total H γ ψ f z = 0)
    (m : x ∈ H) {W : Set Z} (w : W ∈ 𝓝 (1 : Z)) :
    ∃ v ∈ W, 2 * ‖f (branch (base H) x)‖ ≤
      ∑ i : Z ⧸ H, ‖f (branch i x) - f (branch i (v*x))‖ := by
  obtain ⟨ψ,v,a,b,d⟩ := l W w
  have u := a.pull γ h
  have t := (out_iff (base H)).mpr rfl
  refine ⟨v,b,one_term (base H) (fun i => f (branch i x)) (fun i => f (branch i (v*x)))
    (fun i => clipped H (ψ ∘ γ) (branch i x))
    (fun i => clipped H (ψ ∘ γ) (branch i (v*x))) (fun i => u.bound _) ?_ ?_
    (n ψ a x) (n ψ a (v*x))⟩
  · have z : branch (base H) v * branch (base H) x ∈ H := H.mul_mem (d (base H)).1 (H.mul_mem (H.mul_mem (H.inv_mem t) m) t)
    rw [branch_mul,clipped_on z]
    exact u.norm z
  · intro i
    rw [branch_mul,u.translate (d i).1,comp_apply,(d i).2]
    split_ifs <;> rfl

variable [IsTopologicalGroup Z]

theorem detected (h : ∀ z, z ∈ H ↔ γ z ∈ B) (l : Detects H B γ)
    (c : Continuous f) (n : ∀ ψ, Line B ψ → ∀ z, total H γ ψ f z = 0)
    (m : x ∈ H) : f x = 0 := by
  have a := (out_iff (base H)).mpr rfl
  let t := (base H).out
  let y := t * x * t⁻¹
  have b : y ∈ H := H.mul_mem (H.mul_mem a m) (H.inv_mem a)
  have e : branch (base H) y = x := by
    change t⁻¹ * (t*x*t⁻¹) * t = x
    group
  by_contra r
  let D : Z → ℝ := fun v => ∑ i : Z ⧸ H, ‖f (branch i y) - f (branch i (v*y))‖
  have j : Continuous D := by unfold D branch; fun_prop
  have d : D 1 < 2 * ‖f x‖ := by simpa [D] using norm_pos_iff.mpr r
  obtain ⟨v,p,q⟩ := estimate h l n b ((j.tendsto 1) (gt_mem_nhds d))
  rw [e] at q
  exact (not_lt_of_ge q) p

end Twisted
end ReturnComparison.Gaussian
