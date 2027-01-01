import Motives.AbelianVarieties.Shtukas.Galois.AlgebraicPrimes
import Disjoint
import Anchored

/-! This module uses the Gaussian project's actual normalized places. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory

variable {u v : AlgebraicPrime} {g : GalQ}

theorem two_infinite (h : v.p = 0) : v.abs (2 : Qbar) = 2 := by
  simpa using AlgebraicPrime.abs_ratCast_infinite h (2 : ℚ)

theorem finite_lt_one (h : v.p.Prime) : v.abs v.p < 1 :=
  (AlgebraicPrime.abs_p h).trans_lt (inv_lt_one_of_one_lt₀ (mod_cast h.one_lt))

theorem nontrivial (v : AlgebraicPrime) : v.abs.IsNontrivial := by
  rcases v.zero_or_prime with h | h
  · exact ⟨2, by norm_num, by rw [two_infinite h]; norm_num⟩
  · exact ⟨v.p, Nat.cast_ne_zero.mpr h.ne_zero, (finite_lt_one h).ne⟩

theorem same_prime (h : u.abs.IsEquiv v.abs) (p : u.p.Prime) : u.p = v.p := by
  have lt : v.abs u.p < 1 := h.lt_one_iff.mp (finite_lt_one p)
  rcases v.zero_or_prime with e | q
  · have ev : v.abs u.p = (u.p : ℝ) := by
      simpa using AlgebraicPrime.abs_ratCast_infinite e (u.p : ℚ)
    rw [ev] at lt
    exact False.elim ((show 1 < (u.p : ℝ) by exact_mod_cast p.one_lt).not_ge lt.le)
  · by_contra ne
    have nd : ¬ v.p ∣ u.p := fun a => ne (Nat.prime_dvd_prime_iff_eq q p |>.mp a).symm
    exact lt.ne (AlgebraicPrime.abs_natCast_eq_one q nd)

theorem fixed_abs (h : g • v = v) (x : Qbar) : v.abs (g x) = v.abs x := by
  exact (congrArg (fun w : AlgebraicPrime => w.abs (g x)) h).symm.trans
    (by rw [AlgebraicPrime.smul_abs, AlgEquiv.symm_apply_apply])

/-- Nonidentity elements have at most one fixed Gaussian place, even
when infinite places and different residue characteristics are allowed. -/
theorem fixed_unique (ng : g ≠ 1) (hu : g • u = u) (hv : g • v = v) : u = v := by
  have e : u.abs.IsEquiv v.abs := by
    by_contra hn
    exact ng (TwoPlaces.disjoint g (nontrivial u) (nontrivial v) hn (fixed_abs hu) (fixed_abs hv))
  have ep : u.p = v.p := by
    rcases u.zero_or_prime with h | h
    · rcases v.zero_or_prime with k | k
      · exact h.trans k.symm
      · exact (same_prime e.symm k).symm
    · exact same_prime e h
  refine AlgebraicPrime.ext ep ?_
  rcases u.zero_or_prime with h | h
  · have k := ep.symm.trans h
    exact TwoPlaces.normalized ng (a := (2 : Qbar)) (by norm_num)
      (by rw [two_infinite h]; norm_num) ((two_infinite h).trans (two_infinite k).symm)
      (fixed_abs hu) (fixed_abs hv)
  · have k : v.p.Prime := ep ▸ h
    have he : u.abs u.p = v.abs u.p := by
      rw [AlgebraicPrime.abs_p h, ep, AlgebraicPrime.abs_p k]
    exact TwoPlaces.normalized ng (Nat.cast_ne_zero.mpr h.ne_zero) (finite_lt_one h).ne
      he (fixed_abs hu) (fixed_abs hv)

theorem decomposition_disjoint (ne : u ≠ v) :
    MulAction.stabilizer GalQ u ⊓ MulAction.stabilizer GalQ v = ⊥ := by
  apply bot_unique
  intro σ h
  exact Subgroup.mem_bot.mpr (by_contra fun hn => ne (fixed_unique hn h.1 h.2))

theorem levels_separate : Separates GalQ := by
  intro x y ne
  have n : x⁻¹ * y ≠ 1 := mt inv_mul_eq_one.mp ne
  obtain ⟨N, s⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isClosed_singleton (x := x⁻¹ * y)).isOpen_compl (show 1 ≠ x⁻¹ * y from n.symm)
  let q := QuotientGroup.mk' N.toSubgroup
  have : Finite (GalQ ⧸ N.toSubgroup) := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  have fibre (b) : IsOpen {a : GalQ | q a = b} := by
    rw [isOpen_iff_forall_mem_open]
    intro a ha
    refine ⟨_, ?_, N.isOpen.preimage (continuous_const.mul (continuous_id' : Continuous
      (fun x : GalQ => x)) : Continuous fun x => a⁻¹ * x), ?_⟩
    · intro t ht
      exact (QuotientGroup.eq.mpr (show a⁻¹ * t ∈ N.toSubgroup from ht)).symm.trans ha
    · change a⁻¹ * a ∈ N
      rw [inv_mul_cancel]
      exact N.one_mem
  refine ⟨{Q := GalQ ⧸ N.toSubgroup, q := q, fibre := fibre}, ?_⟩
  intro he
  exact s (QuotientGroup.eq.mp he) rfl

end ReturnComparison.Gaussian
