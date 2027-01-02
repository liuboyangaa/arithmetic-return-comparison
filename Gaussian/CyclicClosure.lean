import Gaussian.CyclicKernel

noncomputable section
namespace ReturnComparison.Gaussian
namespace CyclicLift
open GeneralLinearForms.Unique GaussianFoundations Function Subgroup
open GeneralLinearForms.Unique.FullP GeneralLinearForms.Unique.CosetP
open GeneralLinearForms.Unique.CharacterStabilisers
open OpenGroups
open scoped Classical
variable {I : Type} {G H Γ : Cpt} [TotallyDisconnectedSpace Γ]
    {γ : G →ₜ* Γ} {δ : H →ₜ* Γ} {S : G → H → Prop}
    {Φ Q : Subgroup (G × H)} {F : I → G → Prop} {F' : I → H → Prop}

theorem closure_same (k : Strong γ δ S)
    (u : Upto S Φ Q (N G)) {p : G × H} (m : p ∈ Q.topologicalClosure) :
    γ p.1 = δ p.2 := by
  obtain ⟨b,c,d⟩ := closure_pair k u m
  have e := k.2.2.1.same _ _ d
  rw [map_mul,show γ b = 1 from small k c,one_mul] at e
  exact e

theorem kernel_pair (k : Strong γ δ S) (a : Aligned γ δ S Φ)
    (u : Upto S Φ Q (N G)) (p : G × H) (m : p ∈ Q.topologicalClosure) :
    p.1 ∈ N G ↔ p.2 ∈ N H := by
  rcases p with ⟨x,y⟩
  have e : γ x = δ y := closure_same k u m
  by_cases h : γ x = 1
  · obtain ⟨b,c⟩ := ex1 a.1 (show x ∈ componentMapKernel γ from h)
    have r : (x,b) ∈ Q.topologicalClosure := Q.le_topologicalClosure (u.2.2.2.1 c)
    have d : y * b⁻¹ ∈ N H := zero_fiber k a u (by
      simpa using Q.topologicalClosure.mul_mem m (Q.topologicalClosure.inv_mem r))
    exact ((s_iso G H Γ γ δ S k Φ a).1 _ c).trans
      (show b ∈ N H ↔ y ∈ N H by simpa using
        (mul_mem_cancel_left d (y := b)).symm)
  · refine iff_of_false (fun j => h (small k j)) (fun j => h (e.trans ?_))
    exact (CyclicP.identityComponent_eq_ker k.2.1).le j.1.1.1

theorem covers_right (k : Strong γ δ S) (a : Aligned γ δ S Φ)
    (u : Upto S Φ Q (N G)) (y : H) : ∃ x, (x,y) ∈ Q.topologicalClosure := by
  obtain ⟨x,r⟩ := k.1.1 (δ y)
  obtain ⟨z,b⟩ := u.2.2.2.2.2.1 x
  have e : δ z = δ y := (closure_same k u (Q.le_topologicalClosure b)).symm.trans r
  obtain ⟨w,c⟩ := ex2 a.1 (show z⁻¹ * y ∈ componentMapKernel δ by
    change δ (z⁻¹ * y) = 1
    rw [map_mul,map_inv,e,inv_mul_cancel])
  exact ⟨x*w,Q.le_topologicalClosure (by simpa using Q.mul_mem b (u.2.2.2.1 c))⟩

end CyclicLift
end ReturnComparison.Gaussian
