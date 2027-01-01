import Gaussian.Quadratic

/-! Two independent quadratic tests exist at every finite observation.
The two odd primes may depend on the observation. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory NumberField MulAction

variable {a : 𝓞 Qbar} {v w : AlgebraicPrime} {n l : ℤ} {d m q : ℕ}

def selector (q d m : ℕ) (x : 𝓞 Qbar) : 𝓞 Qbar :=
  1 + ((d : 𝓞 Qbar) - 1) * (q : 𝓞 Qbar) ^ m * (1 - x ^ m)

theorem selector_smul (g : GalQ) (q d m : ℕ) (x : 𝓞 Qbar) :
    g • selector q d m x = selector q d m (g • x) := by
  have e (k : ℕ) : g • (k : 𝓞 Qbar) = k :=
    map_natCast (MulSemiringAction.toRingHom GalQ (𝓞 Qbar) g) k
  simp only [selector, smul_add, smul_one, smul_mul', smul_sub, smul_pow', e]

theorem selector_fixed (sv : SplitTest a v n) (norm : (stabilizer GalQ a).Normal)
    (g : GalQ) : v.frob • g • selector q d m (affine l a) =
      g • selector q d m (affine l a) := by
  simp only [selector_smul, affine_smul, split_fixes sv norm]

theorem selector_zero (sv : SplitTest a v n) (pos : 0 < m) (x : 𝓞 Qbar) :
    red v sv.prime (selector v.p d m x) = 1 := by
  have z : red v sv.prime v.p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (AlgebraicPrime.p_mem_ideal sv.prime)
  rw [selector, map_add, map_one, map_mul, map_mul, map_pow, z, zero_pow pos.ne',
    mul_zero, zero_mul, add_zero]

theorem selector_value (sv : SplitTest a v n) (nq : ¬v.p ∣ q)
    {r : ℕ} (e : v.p ^ r = m + 1) (pos : 0 < m) :
    red v sv.prime (selector q d m (affine n a)) = red v sv.prime d := by
  have ne : (q : 𝓞 Qbar) ∉ v.ideal sv.prime := by
    intro mem
    have lt : v.abs q < 1 := by simpa using AlgebraicPrime.mem_ideal.mp mem
    exact lt.ne (AlgebraicPrime.abs_natCast_eq_one sv.prime nq)
  have eq := red_binary sv.prime e (a := (q : 𝓞 Qbar)) (fun g =>
    map_natCast (MulSemiringAction.toRingHom GalQ (𝓞 Qbar) (g ^ r)) q) ne
  have z : red v sv.prime (affine n a) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr sv.zero
  simp only [selector, map_add, map_one, map_mul, map_sub, map_pow, z, eq, zero_pow pos.ne']
  ring

theorem selector_off (sv : SplitTest a v n)
    {r : ℕ} (e : v.p ^ r = m + 1) (fix : ∀ σ : GalQ, σ ^ r • a = a)
    (g : GalQ) (ne : g • a ≠ a) :
    red v sv.prime (g • selector q d m (affine n a)) = 1 := by
  have eq (s : GalQ) : s ^ r • (g • affine n a) = g • affine n a := by
    have h := fix (g⁻¹ * s * (g⁻¹)⁻¹)
    rw [conj_pow, inv_inv] at h
    rw [← mul_smul, show s ^ r * g = g * (g⁻¹ * s ^ r * g) by group,
      mul_smul, affine_smul (g⁻¹ * s ^ r * g), h]
  have i := red_binary sv.prime e eq (mt (sv.unique g) ne)
  rw [selector_smul, selector, map_add, map_one, map_mul, map_sub, map_one, map_pow,
    i, sub_self, mul_zero, add_zero]

theorem one_test (t : Level GalQ) (norm : (stabilizer GalQ a).Normal)
    (le : stabilizer GalQ a ≤ t.q.ker)
    (sv : SplitTest a v n) (sw : SplitTest a w l) (ne : v.p ≠ w.p) :
    ∃ b : Qbar, v.frob b ≠ b ∧ (∀ k, Moves v.frob b k → t.q k = 1) ∧
      ∀ k, ¬ Moves w.frob b k := by
  obtain ⟨d, nz, notone⟩ := nonsquare_test sv.prime sv.odd
  obtain ⟨r, big, fix⟩ := common_power a
  have pow := Nat.one_lt_pow (by omega : r ≠ 0) sv.prime.one_lt
  obtain ⟨m, e, pos⟩ : ∃ m : ℕ, v.p ^ r = m + 1 ∧ 0 < m :=
    ⟨v.p ^ r - 1, by omega, by omega⟩
  let D := selector w.p d m (affine n a)
  obtain ⟨β, be⟩ := IsAlgClosed.exists_pow_nat_eq D.val (by decide : 0 < 2)
  let b : 𝓞 Qbar := ⟨β, IsIntegral.of_pow (by decide : 0 < 2) (be.symm ▸ D.property)⟩
  have sq : b ^ 2 = D := RingOfIntegers.ext be
  have nd : ¬ v.p ∣ w.p := fun h =>
    ne (((Nat.dvd_prime sw.prime).mp h).resolve_left sv.prime.ne_one)
  have val : red v sv.prime (b ^ 2) = red v sv.prime d := by
    rw [sq]
    exact selector_value sv nd e pos
  have m1 := square_moved (b := b) sv.prime sv.odd (by rw [val]; exact nz)
    (by rw [val]; exact notone)
  refine ⟨b, fun h => m1 (RingOfIntegers.ext h), ?_, ?_⟩
  · intro k mk
    suffices k • a = a from le (show k ∈ stabilizer GalQ a from this)
    by_contra bad
    have mv := square_fixed (b := k • b) sv.prime sv.odd
      (by rw [← smul_pow', sq]; exact selector_fixed sv norm k)
      (by rw [← smul_pow', sq]; exact selector_off sv e fix k bad)
    exact mk (RingOfIntegers.ext_iff.mp mv)
  · intro k mk
    have mw := square_fixed (b := k • b) sw.prime sw.odd
      (by rw [← smul_pow', sq]; exact selector_fixed sw norm k)
      (by rw [← smul_pow', sq]; unfold D; rw [selector_smul]; exact selector_zero sw pos _)
    exact mk (RingOfIntegers.ext_iff.mp mw)

theorem two_tests (t : Level GalQ) : TwoTests t := by
  obtain ⟨a, na, norm, le⟩ := level_generator t
  obtain ⟨v, n, _, sv⟩ := split_away na (by decide : (1 : ℕ) ≠ 0)
  obtain ⟨w, l, ne, sw⟩ := split_away na sv.prime.ne_zero
  obtain ⟨b, hb, ib, mb⟩ := one_test t norm le sv sw ne.symm
  obtain ⟨c, hc, ic, mc⟩ := one_test t norm le sw sv ne
  exact ⟨_, _, b, c, ⟨hb, ib, mc⟩, ⟨hc, ic, mb⟩⟩

end ReturnComparison.Gaussian
