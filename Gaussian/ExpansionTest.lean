import Gaussian.Expands

/-! One-sided expansion tests separate all normalized places. -/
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
variable [Sheaves L] [Places L] {w : L.Place} {u v : AlgebraicPrime}

theorem eq_of_expansion (h : ∀ x : Qbar, x ≠ 0 → 1 < u.abs x → 1 < v.abs x) :
    u = v := by
  have e : u.abs.IsEquiv v.abs := by
    refine AbsoluteValue.isEquiv_of_lt_one_imp (nontrivial u) fun x k => ?_
    by_cases n : x = 0
    · simp [n]
    have l := h x⁻¹ (inv_ne_zero n)
    rw [map_inv₀,map_inv₀,one_lt_inv₀ (u.abs.pos n),one_lt_inv₀ (v.abs.pos n)] at l
    exact l k
  have ep : u.p = v.p := by
    rcases u.zero_or_prime with a | a
    · rcases v.zero_or_prime with b | b
      · exact a.trans b.symm
      · exact (same_prime e.symm b).symm
    · exact same_prime e a
  have z : ∃ a : Qbar, a ≠ 0 ∧ u.abs a ≠ 1 ∧ u.abs a = v.abs a := by
    rcases u.zero_or_prime with p | p
    · exact ⟨2,by norm_num,by rw [two_infinite p]; norm_num,
        (two_infinite p).trans (two_infinite (ep.symm.trans p)).symm⟩
    · have k : v.p.Prime := ep ▸ p
      exact ⟨u.p,Nat.cast_ne_zero.mpr p.ne_zero,(finite_lt_one p).ne,by
        rw [AlgebraicPrime.abs_p p,ep,AlgebraicPrime.abs_p k]⟩
  obtain ⟨a,n,t,l⟩ := z
  obtain ⟨c, _, eq⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp e
  have hc : u.abs a ^ c = u.abs a := (congrFun eq a).trans l.symm
  have ec : c = 1 := by
    have f := congrArg Real.log hc
    rw [Real.log_rpow (u.abs.pos n)] at f
    exact mul_right_cancel₀ (Real.log_ne_zero_of_pos_of_ne_one (u.abs.pos n) t)
      (f.trans (one_mul _).symm)
  subst c
  exact AlgebraicPrime.ext ep
    (AbsoluteValue.ext fun x => (Real.rpow_one (u.abs x)).symm.trans (congrFun eq x))

end Scalars
end ReturnComparison.Gaussian
