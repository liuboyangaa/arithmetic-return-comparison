import Gaussian.LocalChange

/-! Continuous automorphisms of the nonarchimedean local product
preserve the connected factor and induce a quotient automorphism. -/
noncomputable section
namespace ReturnComparison.Gaussian
open QuaternionForms QuaternionForms.Spin
open GaussianFoundations.Lie Function Topology Set
namespace LocalRigidity
variable {p : Nat.Primes} {W : Type} [Group W] [TopologicalSpace W]
 [TotallyDisconnectedSpace W]

theorem weil_disconnected (p : Nat.Primes) :
    TotallyDisconnectedSpace (WeilGroup p) := by infer_instance

theorem trivial_on_spin (e : (W × S3) ≃ₜ* (W × S3)) (u : S3) :
    (e (1,u)).1 = 1 := by
  have h : Continuous (fun v : S3 => (e (1,v)).1) :=
    (e.continuous.comp (continuous_const.prodMk continuous_id)).fst
  exact (TotallyDisconnectedSpace.eq_of_continuous _ h u 1).trans
    (congrArg Prod.fst (map_one e))

theorem factors (e : (W × S3) ≃ₜ* (W × S3)) (w : W) (u : S3) :
    (e (w,u)).1 = (e (w,1)).1 := by
  rw [show (w,u) = (w,1) * (1,u) by simp,map_mul,Prod.fst_mul,trivial_on_spin,mul_one]

def onWeil (e : (W × S3) ≃ₜ* (W × S3)) : W ≃ₜ* W where
  toFun w := (e (w,1)).1
  invFun w := (e.symm (w,1)).1
  left_inv w := (factors e.symm (e (w,1)).1 (e (w,1)).2).symm.trans
    (congrArg Prod.fst (e.symm_apply_apply _))
  right_inv w := (factors e (e.symm (w,1)).1 (e.symm (w,1)).2).symm.trans
    (congrArg Prod.fst (e.apply_symm_apply _))
  map_mul' u v := by rw [show (u*v,(1:S3)) = (u,1)*(v,1) by simp,map_mul]; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def onSpin (e : (W × S3) ≃ₜ* (W × S3)) : S3 ≃ₜ* S3 where
  toFun u := (e (1,u)).2
  invFun u := (e.symm (1,u)).2
  left_inv u := by
    change (e.symm (1,(e (1,u)).2)).2 = _
    rw [show ((1:W),(e (1,u)).2) = e (1,u) from Prod.ext (trivial_on_spin e u).symm rfl,e.symm_apply_apply]
  right_inv u := by
    change (e (1,(e.symm (1,u)).2)).2 = _
    rw [show ((1:W),(e.symm (1,u)).2) = e.symm (1,u) from Prod.ext (trivial_on_spin e.symm u).symm rfl,e.apply_symm_apply]
  map_mul' u v := by rw [show ((1:W),u*v) = (1,u)*(1,v) by simp,map_mul]; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end LocalRigidity
end ReturnComparison.Gaussian
