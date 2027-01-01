import Gaussian.CircleSign

/-! Normalize the image of a quaternion axis, then restrict to its
centralizer. -/
noncomputable section
namespace ReturnComparison.Gaussian
open QuaternionForms QuaternionForms.Spin
open GaussianFoundations.Lie Function Topology Set
namespace LocalRigidity
variable {p : Nat.Primes} {W : Type} [Group W] [TopologicalSpace W]
 [TotallyDisconnectedSpace W]

open GaussianFoundations.Lie.S3 (I)

theorem spin_minus (e : S3 ≃ₜ* S3) : e (-1) = -1 := by
  have t : e (-1) * e (-1) = 1 := by rw [← map_mul,show (-1 : S3) * -1 = 1 by simp,map_one]
  refine (S3.sq_eq_one t).resolve_left ?_
  intro h
  have l : (-1 : S3) = 1 := e.injective (h.trans (map_one e).symm)
  have := congrArg (fun x : S3 => x.val.re) l
  norm_num at this

theorem axis (e : S3 ≃ₜ* S3) : ∃ g : S3, g * e I * g⁻¹ = I := by
  have l : I * I = -1 := by simp [S3.ext_iff]
  have a : e I * e I = -1 := by rw [← map_mul,l,spin_minus]
  apply S3.conj_of_re
  have t := congrArg (fun x : S3 => x.val.re) a
  simp at t
  change _ = (0 : ℝ)
  nlinarith [S3.sum_sq (e I)]

theorem circle_action (e : S3 ≃ₜ* S3) {g : S3} (k : g * e I * g⁻¹ = I) :
    ∃ f : Circle →* Circle, Injective f ∧ Continuous f ∧
      ∀ z, ofCircle (f z) = g * e (ofCircle z) * g⁻¹ := by
  let r := (MulAut.conj g).toMonoidHom.comp (e.toMonoidHom.comp ofCircle)
  have m (z : Circle) : r z ∈ circle := by
    have h := mem_circle'.mp (show ofCircle z ∈ circle from ⟨z,rfl⟩)
    have w := congrArg ((MulAut.conj g).toMonoidHom.comp e.toMonoidHom) h
    rw [map_mul,map_mul,map_inv] at w
    apply mem_circle'.mpr
    change r z * (g * e I * g⁻¹) * (r z)⁻¹ = g * e I * g⁻¹ at w
    rwa [k] at w
  choose f t using fun z => (show ∃ x, ofCircle x = r z from m z)
  refine ⟨MonoidHom.mk' f (fun a b => ofCircle_injective (by rw [map_mul,t,t,t,map_mul])),
    ?_,?_,t⟩
  · intro a b l
    have n : r a = r b := (t a).symm.trans ((congrArg ofCircle l).trans (t b))
    exact ofCircle_injective (e.injective ((MulAut.conj g).injective n))
  · apply (continuous_ofCircle.isClosedEmbedding ofCircle_injective).continuous_iff.mpr
    change Continuous (ofCircle ∘ f)
    rw [show ofCircle ∘ f = r from funext t]
    change Continuous (fun z => g * e (ofCircle z) * g⁻¹)
    fun_prop

end LocalRigidity
end ReturnComparison.Gaussian
