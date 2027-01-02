import Gaussian.CyclicFamily

noncomputable section
namespace ReturnComparison.Gaussian
namespace CyclicLift
open GeneralLinearForms.Unique GaussianFoundations Function Subgroup
open GeneralLinearForms.Unique.FullP GeneralLinearForms.Unique.CosetP
open GeneralLinearForms.Unique.CharacterStabilisers
open OpenGroups
open scoped Classical
variable {I : Type} {G H Γ : Cpt}
    {γ : G →ₜ* Γ} {δ : H →ₜ* Γ} {S : G → H → Prop}
    {Φ Q : Subgroup (G × H)} {F : I → G → Prop} {F' : I → H → Prop}


variable {C : Subgroup (G × H)} {σ : Γ}
  {f : componentMapKernel γ ≃ₜ* componentMapKernel δ}



open WeilDescent
variable [(N G).Normal] [(N H).Normal]
    {e : G ⧸ N G ≃ₜ* H ⧸ N H}

theorem move_source (v : Traced (Γ := Γ) F F' γ δ e)
    {c : G} (b : γ c = 1) :
    Traced (Γ := Γ) F F' γ δ (adjust e (QuotientGroup.mk c)) := by
  obtain ⟨R,m,z,a,k⟩ := v
  refine ⟨R,m,z,adjust a ⟨c,b⟩,fun u => ?_⟩
  obtain ⟨w,l,j⟩ := k u
  let d : pre γ (cyclic u) := ⟨c,show γ c ∈ cyclic u by rw [b];exact one_mem _⟩
  refine ⟨adjust w d,fun x => ?_,fun x z r => ?_⟩
  · obtain ⟨p,q,t⟩ := l (d*x*d⁻¹)
    rw [adjust_apply]
    refine ⟨?_,?_,?_⟩
    · change γ (c*x.val*c⁻¹) = _ at p
      simpa only [map_mul,map_inv,b,one_mul,inv_one,mul_one] using p
    · change R (c*x.val*c⁻¹) _ at q
      have h := m.2.2.1.conj _ _ c⁻¹ 1 q (by rw [map_inv,b,inv_one,map_one])
      simpa [mul_assoc] using h
    · rw [adjust_apply,← QuotientGroup.mk_inv,← QuotientGroup.mk_mul,← QuotientGroup.mk_mul]
      exact t
  · rw [adjust_apply,adjust_apply]
    apply j
    change c * x.val * c⁻¹ = c * z.val * c⁻¹
    rw [r]

end CyclicLift
end ReturnComparison.Gaussian
