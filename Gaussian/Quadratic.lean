import Gaussian.Split

/-! Quadratic radicals at two split odd primes. The choice of a
nonsquare uses only the rational residue field. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory NumberField MulAction

variable {v w : AlgebraicPrime} {a b : 𝓞 Qbar}

theorem red_char (hp : v.p.Prime) : CharP ((𝓞 Qbar) ⧸ v.ideal hp) v.p := by
  apply (CharP.charP_iff_prime_eq_zero hp).mpr
  simpa only [map_natCast] using (Ideal.Quotient.eq_zero_iff_mem.mpr (AlgebraicPrime.p_mem_ideal hp))

theorem nonsquare_test (hp : v.p.Prime) (odd : v.p ≠ 2) :
    ∃ d : ℕ, red v hp d ≠ 0 ∧ (red v hp d) ^ (v.p / 2) ≠ 1 := by
  have := Fact.mk hp
  have := red_char hp
  let e := ZMod.castHom (dvd_refl v.p) ((𝓞 Qbar) ⧸ v.ideal hp)
  obtain ⟨x, ns⟩ := FiniteField.exists_nonsquare (F := ZMod v.p)
    (by rw [ZMod.ringChar_zmod_n]; exact odd)
  have nx : x ≠ 0 := fun h => ns (h.symm ▸ IsSquare.zero)
  have k : red v hp x.val = e x := by
    rw [map_natCast, ← map_natCast e, ZMod.natCast_zmod_val]
  refine ⟨x.val, ?_, ?_⟩
  · rw [k, ← map_zero e]
    exact mt (fun h => e.injective h) nx
  · rw [k, ← map_pow, ← map_one e]
    exact mt (fun h => e.injective h) (mt (ZMod.euler_criterion v.p nx).mpr ns)

theorem square_residue (hp : v.p.Prime) (odd : v.p ≠ 2) (b : 𝓞 Qbar) :
    red v hp (v.frob • b) = red v hp (b ^ 2) ^ (v.p / 2) * red v hp b := by
  have e := red_power hp
    (show v.frob ∈ slice (localGroup v hp) ((1 : ℕ) : ℤ) by
      simpa using (local_first hp).mpr (AlgebraicPrime.isFrob_frob hp)) b
  have eq : 2 * (v.p / 2) + 1 = v.p := by
    obtain ⟨d, hd⟩ := hp.odd_of_ne_two odd
    omega
  rw [e, pow_one, map_pow, ← pow_mul, ← pow_succ, eq]

theorem square_moved (hp : v.p.Prime) (odd : v.p ≠ 2)
    (nz : red v hp (b ^ 2) ≠ 0) (ne : red v hp (b ^ 2) ^ (v.p / 2) ≠ 1) :
    v.frob • b ≠ b := by
  have nonzero : red v hp b ≠ 0 := fun h => nz (by simp only [map_pow, h, zero_pow (by decide : 2 ≠ 0)])
  intro bad
  have e := square_residue hp odd b
  rw [bad] at e
  exact ne (mul_right_cancel₀ nonzero (e.symm.trans (one_mul _).symm))

theorem square_fixed (hp : v.p.Prime) (odd : v.p ≠ 2) (fix : v.frob • (b ^ 2) = b ^ 2)
    (eq : red v hp (b ^ 2) = 1) : v.frob • b = b := by
  have := red_char hp
  apply lift_root (v.ideal hp) (m := 2)
  · intro bad
    have dv := (CharP.cast_eq_zero_iff ((𝓞 Qbar) ⧸ v.ideal hp) v.p 2).mp
      (by rw [← map_natCast (Ideal.Quotient.mk (v.ideal hp))]; exact Ideal.Quotient.eq_zero_iff_mem.mpr bad)
    exact odd ((Nat.dvd_prime Nat.prime_two).mp dv |>.resolve_left hp.ne_one)
  · intro bad
    have e : red v hp b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr bad
    rw [map_pow, e, zero_pow (by decide : 2 ≠ 0)] at eq
    exact zero_ne_one eq
  · rw [← smul_pow', fix]
  · change red v hp _ = red v hp _
    rw [square_residue hp odd, eq, one_pow, one_mul]


end ReturnComparison.Gaussian
