import Gaussian.SpinAxis

/-! The connected part of a coordinate change is inner. -/
noncomputable section
namespace ReturnComparison.Gaussian
open QuaternionForms QuaternionForms.Spin
open GaussianFoundations.Lie Function Topology Set
namespace LocalRigidity
variable {p : Nat.Primes} {W : Type} [Group W] [TopologicalSpace W]
 [TotallyDisconnectedSpace W]

theorem circle_real (e : S3 ≃ₜ* S3) (z : Circle) :
    (e (ofCircle z)).val.re = (ofCircle z).val.re := by
  obtain ⟨g,k⟩ := axis e
  obtain ⟨f,i,c,h⟩ := circle_action e k
  rw [← S3.re_conj g (e (ofCircle z)),← h]
  rcases circle_exponent i c with l | l
  · rw [l]
  · rw [l,map_inv]
    change ((ofCircle z).val⁻¹).re = _
    rw [S3.inv_eq]
    simp

theorem spin_inner (e : S3 ≃ₜ* S3) : ∃ g : S3, ∀ u, e u = g * u * g⁻¹ := by
  refine QuaternionForms.Supplement.exists_conj (MonoidHom.id S3) e.toMonoidHom ?_
  intro u
  change u.val.re = (e u).val.re
  let z := Circle.exp u.val.re.arccos
  have l : (ofCircle z).val.re = u.val.re := by
    have p := abs_le.mp (QuaternionForms.Spin.abs_re_le u)
    change (z : ℂ).re = _
    simpa [z,Complex.exp_ofReal_mul_I_re] using Real.cos_arccos p.1 p.2
  obtain ⟨g,r⟩ := S3.conj_of_re (a := ofCircle z) (b := u) l
  rw [← r,map_mul,map_mul,map_inv,S3.re_conj,S3.re_conj,circle_real]

theorem classify (e : (W × S3) ≃ₜ* (W × S3)) :
    ∃ (r : W ≃ₜ* W) (c : W →ₜ* S3) (g : S3),
      (∀ w, c w = 1 ∨ c w = -1) ∧
      ∀ w u, e (w,u) = (r w,c w * (g * u * g⁻¹)) := by
  obtain ⟨g,k⟩ := spin_inner (onSpin e)
  exact ⟨onWeil e,twist e,g,sign_twist e,fun w u => by rw [normal_form,k]⟩

end LocalRigidity
end ReturnComparison.Gaussian
