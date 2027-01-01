import Gaussian.ClosureLabels

/-! For each conjugator of two closed images there is a unique
continuous local change of variables, with continuous inverse. -/
noncomputable section
namespace ReturnComparison.Gaussian
open Function Topology Set
namespace ClosureComparison
variable {W U : Type} [Group W] [TopologicalSpace W]
  [Group U] [TopologicalSpace U] [IsTopologicalGroup U]

theorem reparametrize {r s : W →ₜ* U} (i : IsClosedEmbedding r)
    (j : IsClosedEmbedding s) {y : U}
    (e : range s = range (fun t => y * r t * y⁻¹)) :
    ∃! h : W ≃ₜ* W, ∀ t, s t = y * r (h t) * y⁻¹ := by
  have u (t : W) : ∃ w, r w = y⁻¹ * s t * y := by
    obtain ⟨w,k⟩ := e.le (mem_range_self t)
    refine ⟨w,?_⟩
    rw [← k]
    group
  have v (t : W) : ∃ w, s w = y * r t * y⁻¹ := e.ge ⟨t,rfl⟩
  choose h a using u
  choose g b using v
  have l (t) : s t = y * r (h t) * y⁻¹ := by rw [a]; group
  have c : Continuous h :=
    i.continuous_iff.mpr (by
      change Continuous (fun t => r (h t))
      simp only [a]
      fun_prop)
  have d : Continuous g :=
    j.continuous_iff.mpr (by
      change Continuous (fun t => s (g t))
      simp only [b]
      fun_prop)
  refine ⟨{ toFun := h, invFun := g,
            left_inv := fun t => j.injective ((b (h t)).trans (l t).symm)
            right_inv := fun t => i.injective (by rw [a,b];group)
            map_mul' := fun t w => i.injective (by rw [map_mul,a,a,a,map_mul];group)
            continuous_toFun := c
            continuous_invFun := d },l,fun k m => ?_⟩
  ext t : 1
  exact i.injective (mul_left_cancel (mul_right_cancel ((m t).symm.trans (l t))))

end ClosureComparison
end ReturnComparison.Gaussian
