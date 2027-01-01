import Gaussian.HeightSeminorm

/-! Compress two simultaneous tests into a single algebraic number.
Only finitely many ratios of heights occur as the conjugator varies. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Lin.Sub
open GaussianFoundations.Places
open GaussianFoundations.Motives (ordAt HasOrder ae_ordAt ordAt_add ordAt_inf eq_of_ae_place continuous_ordAt)
open ShtukaTheory ShtukaTheory.ModelOverPrimes
open Filter MeasureTheory Topology
open scoped ENNReal
namespace Scalars
variable {L : Lin} [World L] {A B : Zones L} {f g : L.Map Unit Unit} {U V : L.Div}
variable {x y : Qbar} {a : GalQ} {M : Mx A} {N : Mx B}

theorem height_locally_constant (M : Mx A) (N : Mx B) (x : Qbar) :
    IsLocallyConstant (fun a : GalQ => distortion M N x (a x)) := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun g =>
    ⟨(g⁻¹ * ·) ⁻¹' MulAction.stabilizer GalQ x,
      (stabilizer_isOpen_of_isIntegral x).preimage (by fun_prop),by simp,fun k hk => ?_⟩
  have f : g.symm (k x) = x := hk
  rw [g.symm_apply_eq.mp f]

theorem of_quotient (n : x ≠ 0) (k : y ≠ 0)
    (e : distortion M N (x * y⁻¹) (a (x * y⁻¹)) = 0) :
    distortion M N x (a x) = distortion M N y (a y) := by
  have z := mul_ne_zero n (inv_ne_zero k)
  have t := height_mul M N a z k
  have r := height_mul M N a (inv_ne_zero z) n
  rw [e,zero_add,inv_mul_cancel_right₀ k] at t
  rw [height_inv _ _ _ z,e,zero_add,mul_inv_rev,inv_inv,inv_mul_cancel_right₀ n] at r
  exact t.antisymm r

theorem compress (M : Mx A) (N : Mx B) (n : x ≠ 0) (k : y ≠ 0) :
    ∃ z : Qbar, z ≠ 0 ∧ ∀ a : GalQ, distortion M N z (a z) = 0 →
      distortion M N x (a x) = 0 ∧ distortion M N y (a y) = 0 := by
  have c := (height_locally_constant M N x).comp₂
    (height_locally_constant M N y) (· / ·)
  obtain ⟨b,h⟩ := c.range_finite.bddAbove
  obtain ⟨m,l⟩ := exists_nat_gt b
  refine ⟨x * (y^m)⁻¹,mul_ne_zero n (inv_ne_zero (pow_ne_zero _ k)),fun a e => ?_⟩
  have f := of_quotient n (pow_ne_zero m k) e
  rw [height_pow _ _ _ k] at f
  have j : distortion M N y (a y) = 0 := by
    by_contra d
    apply l.not_ge
    have p : distortion M N x (a x) / distortion M N y (a y) ≤ b := h ⟨a,rfl⟩
    rwa [f,mul_div_cancel_right₀ _ d] at p
  exact ⟨by rw [f,j,mul_zero],j⟩

end Scalars
end ReturnComparison.Gaussian
