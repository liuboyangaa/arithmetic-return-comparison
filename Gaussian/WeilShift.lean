import Gaussian.WeilResidue

/-! Transport the Artin value along the change of absolute prime.
The field embedding is changed at the same time. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Ideles
open QuaternionForms QuaternionForms.Weil QuaternionForms.Weil.Numbers
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate PlaceOf atPlace)
open RamanujanSelberg (Pl)
open LocalLanglandsTheory NumberField Filter Topology Function
open scoped Pointwise ComplexConjugate
open Parameters Realization
variable {W : Candidate} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
  {Z Y : Type} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
  [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
  {F : Frames Z} {G : Frames Y} {θ : Z →ₜ* W.W} {ψ : Y →ₜ* W.W}
  {p : Nat.Primes} {v : Pl K} {m d : ℕ} {x : Z} {σ : GQ} {a : Class K}

variable {c : SU2} {g : WeilGroup p × S3}

omit [NumberField K] [IsTopologicalGroup Z] in
theorem conjugate_fixes (l : Linked F θ) {z : Z} :
    θ z ∈ W.sub i ↔ θ (x*z*x⁻¹) ∈ W.sub (shift F x i) := by
  rw [shift_eq l,map_mul,map_mul,map_inv,sub_act,sub_act,← act_mul]
  rw [mul_assoc _ (θ x)⁻¹,inv_mul_cancel,mul_one,act_mul]
  have a : Injective (fun j : K →+* Qb => W.act (θ x) j) := by
    intro j k b
    simpa only [← act_mul,inv_mul_cancel,act_one] using congrArg (W.act (θ x)⁻¹) b
  exact a.eq_iff.symm

omit [IsTopologicalGroup Z] in
theorem conjugate_class (h : W.IsWeil) (l : Linked F θ) {z : Z} (r : θ z ∈ W.sub i) :
    W.artin (shift F x i) (θ (x*z*x⁻¹)) = W.artin i (θ z) := by
  rw [shift_eq l,map_mul,map_mul,map_inv]
  exact (h.abelian _ _).move _ _ r

theorem conjugate_loc (e : res (F.emb p) g.1 = F.π x * σ * (F.π x)⁻¹)
    (r : Lie.S3.equivSU2 g.2 = c) :
    Mul.mul (α := Z) x (F.datum.loc p x σ c) * x⁻¹ = F.adic p g := by
  let y : Z := (F.datum.w p (F.π x * σ * (F.π x)⁻¹) * F.datum.s p c)
  change x * (x⁻¹ * y * x) * x⁻¹ = _
  rw [← mul_assoc x, mul_inv_cancel_left,mul_inv_cancel_right]
  change F.adic p (Realization.decode (F.emb p) (F.π x * σ * (F.π x)⁻¹),1) *
    F.adic p (1,Lie.S3.equivSU2.symm c) = _
  rw [← e,decode_res,← r,Lie.S3.equivSU2.symm_apply_apply,← map_mul]
  simp

end WeilDescent
end ReturnComparison.Gaussian
