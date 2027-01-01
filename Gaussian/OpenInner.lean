import Gaussian.OpenCocycle

/-! Class preserving over the component group and trivial on
the quotient by the closed derived group implies inner by the
derived group. The cohomological step must use Hilbert. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace OpenGroups
open GeneralLinearForms.Unique GaussianFoundations Subgroup Function
open scoped Classical Topology

variable {G Γ : Cpt}

theorem rigid_derived (cc : St_centre) (f : St_flat) (t : LocallyTrivialCocycleTrivial)
    (h : Hilbert G) (b : CentralIsogenyKernel G = ⊥)
    (a : G ≃ₜ* G) (m : ∀ g, a g * g⁻¹ ∈ Der G)
    (u : ∀ g, ∃ y ∈ G0 G, a g = y*g*y⁻¹)
    {y : G} (k : y ∈ G0 G) (e : ∀ x ∈ G0 G, a x = y*x*y⁻¹) :
    ∃ d ∈ Der G, ∀ g, a g = d*g*d⁻¹ := by
  obtain ⟨d,j,i,w⟩ := adjust_component cc k e
  obtain ⟨z,r,_,l,_⟩ := cc.2 G
  have sub : Der G ≤ G0 G := l ▸ le_sup_right
  obtain ⟨X,v,n⟩ := f G h
  let p : G →* G := (MulAut.conj d⁻¹).toMonoidHom.comp a.toMonoidHom
  have pval (x : G) : p x = d⁻¹ * a x * d := by
    change d⁻¹ * a x * (d⁻¹)⁻¹ = _
    rw [inv_inv]
  have fixed (x : G) (q : x ∈ G0 G) : p x = x := by
    rw [pval,w _ q]
    group
  have loc (g : G) : ∃ y ∈ G0 G, p g = y*g*y⁻¹ := by
    obtain ⟨x,xx,ax⟩ := u g
    refine ⟨d⁻¹*x,mul_mem (inv_mem i) xx,?_⟩
    rw [pval,ax]
    group
  have delta (g : G) : p g * g⁻¹ ∈ Der G := by
    rw [pval,show d⁻¹ * a g * d * g⁻¹ = d⁻¹ * (a g * g⁻¹) * (g*d*g⁻¹) by group]
    exact mul_mem (mul_mem (inv_mem j) (m g)) (r.conj_mem _ j g)
  obtain ⟨c,q,act⟩ := straighten t v (n.trans b) p
    (central_difference delta fixed sub) fixed loc
  refine ⟨d*c⁻¹,mul_mem j (inv_mem q.2),fun g => ?_⟩
  calc
    a g = d * p g * d⁻¹ := by rw [pval]; group
    _ = d*c⁻¹*g*(d*c⁻¹)⁻¹ := by rw [act]; group

end OpenGroups

end ReturnComparison.Gaussian
