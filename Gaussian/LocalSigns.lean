import Gaussian.WeilAutomorphisms

/-! The off-diagonal character has values in the two-element
center. Conversely every such character gives a genuine group
coordinate change; this does not assert geometric realization. -/
noncomputable section
namespace ReturnComparison.Gaussian
open QuaternionForms QuaternionForms.Spin
open GaussianFoundations.Lie Function Topology Set
namespace LocalRigidity
variable {p : Nat.Primes} {W : Type} [Group W] [TopologicalSpace W]
 [TotallyDisconnectedSpace W]


def twist (e : (W × S3) ≃ₜ* (W × S3)) : W →ₜ* S3 where
  toFun w := (e (w,1)).2
  map_one' := congrArg Prod.snd (map_one e)
  map_mul' u v := by rw [show (u*v,(1:S3)) = (u,1)*(v,1) by simp,map_mul]; rfl
  continuous_toFun := by fun_prop

theorem sign_twist (e : (W × S3) ≃ₜ* (W × S3)) (w : W) :
    twist e w = 1 ∨ twist e w = -1 := by
  apply QuaternionForms.Spin.mem_center.mp
  rw [Subgroup.mem_center_iff]
  intro a
  obtain ⟨u,rfl⟩ := (onSpin e).surjective a
  have t : (1,u) * (w,1) = (w,1) * (1,u) := by simp
  exact congrArg Prod.snd ((map_mul e _ _).symm.trans
    ((congrArg e t).trans (map_mul e _ _)))

theorem normal_form (e : (W × S3) ≃ₜ* (W × S3)) (w : W) (u : S3) :
    e (w,u) = (onWeil e w,twist e w * onSpin e u) := by
  refine Prod.ext (factors e w u) ?_
  rw [show (w,u) = (w,1) * (1,u) by simp,map_mul]
  rfl

omit [TotallyDisconnectedSpace W] in
theorem of_sign (c : W →ₜ* S3) (z : ∀ w, c w = 1 ∨ c w = -1) :
    ∃ e : (W × S3) ≃ₜ* (W × S3), ∀ w u, e (w,u) = (w,c w * u) := by
  refine ⟨{ toFun := fun t => (t.1,c t.1 * t.2)
            invFun := fun t => (t.1,(c t.1)⁻¹ * t.2)
            left_inv := by intro t; simp
            right_inv := by intro t; simp
            map_mul' := ?_
            continuous_toFun := by fun_prop
            continuous_invFun := by fun_prop },fun _ _ => rfl⟩
  rintro ⟨x,u⟩ ⟨y,v⟩
  have l := Subgroup.mem_center_iff.mp (QuaternionForms.Spin.mem_center.mpr (z y)) u
  simp only [Prod.mk_mul_mk,map_mul,← mul_assoc]
  rw [mul_assoc (c x) u, l]
  simp only [mul_assoc]

end LocalRigidity
end ReturnComparison.Gaussian
