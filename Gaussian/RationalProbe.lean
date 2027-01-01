import Gaussian.Response

/-! Rational scalars isolate every rational prime and infinity,
including the two primes exempted by Tied. -/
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

theorem finite_probe (p : ℕ) (h : p.Prime) :
    logSize (p : Qbar)⁻¹ ⊔ 0 = Real.log (p : ℝ) • oneOver p := by
  have l : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast h.one_lt)
  funext u
  change max (Real.log (u.abs (p : Qbar)⁻¹)) 0 = Real.log (p : ℝ) * oneOver p u
  rw [map_inv₀,Real.log_inv]
  rcases u.zero_or_prime with a | a
  · have f : u.abs p = (p : ℝ) := by
      simpa using AlgebraicPrime.abs_ratCast_infinite a (p : ℚ)
    simp [f,oneOver,a,Ne.symm h.ne_zero,l.le]
  by_cases e : u.p = p
  · subst p
    simp [AlgebraicPrime.abs_p a,oneOver,Real.log_inv,l.le]
  · have k : ¬u.p ∣ p := fun d => e ((Nat.prime_dvd_prime_iff_eq a h).mp d)
    simp [AlgebraicPrime.abs_natCast_eq_one a k,oneOver,e]

theorem infinite_probe : logSize (2 : Qbar) ⊔ 0 = Real.log 2 • oneOver 0 := by
  funext u
  change max (Real.log (u.abs 2)) 0 = Real.log 2 * oneOver 0 u
  rcases u.zero_or_prime with h | h
  · simp [two_infinite h,oneOver,h,(Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le]
  · have b : u.abs 2 ≤ 1 := by simpa using AlgebraicPrime.abs_natCast_le h 2
    simp [oneOver,h.ne_zero,Real.log_nonpos (u.abs.nonneg _) b]

theorem rational_probe {p : ℕ} (h : p = 0 ∨ p.Prime) :
    ∃ (x : Qbar) (t : ℝ), x ≠ 0 ∧ 0 < t ∧ (∀ a : GalQ, a x = x) ∧
      logSize x ⊔ 0 = t • oneOver p := by
  rcases h with rfl | k
  · exact ⟨2,_,by norm_num,Real.log_pos (by norm_num),fun a => by rw [map_ofNat],infinite_probe⟩
  · exact ⟨(p : Qbar)⁻¹,_,inv_ne_zero (Nat.cast_ne_zero.mpr k.ne_zero),
      Real.log_pos (by exact_mod_cast k.one_lt),fun _ => by simp,finite_probe p k⟩

end Scalars
end ReturnComparison.Gaussian
