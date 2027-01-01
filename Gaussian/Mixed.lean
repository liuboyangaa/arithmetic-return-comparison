import Gaussian.Positive

/-! Two distinct prolongations cannot occur in a first slice if all
positive return labels are local somewhere over the same rational prime.

A common power fixing one algebraic integer supplies a residue idempotent
at *every* prime above p. No choice of a generator of a residue field or
simultaneous residue-field identifications is necessary. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory NumberField

theorem lift_root {R : Type} [CommRing R] [IsDomain R] (J : Ideal R) [J.IsPrime]
    {b d : R} {m : ℕ} (hm : (m : R) ∉ J) (hd : d ∉ J)
    (eq : b ^ m = d ^ m) (cong : Ideal.Quotient.mk J b = Ideal.Quotient.mk J d) :
    b = d := by
  have e := geom_sum₂_mul b d m
  rw [eq, sub_self, mul_eq_zero, sub_eq_zero] at e
  refine e.resolve_left fun k => ?_
  have h := congrArg (Ideal.Quotient.mk J) k
  simp only [map_sum, map_mul, map_pow, cong, geom_sum₂_self, map_zero] at h
  have ne := mt Ideal.Quotient.eq_zero_iff_mem.mp hd
  exact hm (Ideal.Quotient.eq_zero_iff_mem.mp
    (by simpa using (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ ne)))

theorem common_power (a : 𝓞 Qbar) : ∃ r : ℕ, 2 ≤ r ∧ ∀ g : GalQ, g ^ r • a = a := by
  obtain ⟨N, le⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (stabilizer_isOpen_of_isIntegral (K := ℚ) a.val) (by simp)
  let H := N.toSubgroup
  have : Finite (GalQ ⧸ H) := H.quotient_finite_of_isOpen N.isOpen
  have k : 0 < Nat.card (GalQ ⧸ H) := Nat.card_pos
  refine ⟨Nat.card (GalQ ⧸ H) * 2, by omega, fun g => RingOfIntegers.ext ?_⟩
  have h : g ^ (Nat.card (GalQ ⧸ H) * 2) ∈ H := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, pow_mul, pow_card_eq_one', one_pow]
  exact le h

variable {v w : AlgebraicPrime} {r m : ℕ} {g : GalQ}

abbrev red (v : AlgebraicPrime) (hp : v.p.Prime) := Ideal.Quotient.mk (v.ideal hp)

theorem red_power (hp : v.p.Prime) (h : g ∈ slice (localGroup v hp) r)
    (b : 𝓞 Qbar) : red v hp (g • b) = (red v hp b) ^ (v.p ^ r) := by
  rw [← map_pow]
  exact Ideal.Quotient.eq.mpr (power_residue hp h b.property)

theorem red_binary (hp : v.p.Prime) (e : v.p ^ r = m + 1)
    {a : 𝓞 Qbar} (fix : ∀ σ : GalQ, σ ^ r • a = a)
    (ha : a ∉ v.ideal hp) : red v hp a ^ m = 1 := by
  have hg := slice_pow ((local_first hp).mpr (AlgebraicPrime.isFrob_frob hp)) r
  have h := red_power hp (by simpa using hg :
      v.frob ^ r ∈ slice (localGroup v hp) r) a
  rw [fix, e, pow_succ] at h
  exact mul_right_cancel₀ (mt Ideal.Quotient.eq_zero_iff_mem.mp ha) (h.symm.trans (one_mul _).symm)

theorem exponent_good (hp : v.p.Prime) (hr : 0 < r) (e : v.p ^ r = m + 1) :
    (m : 𝓞 Qbar) ∉ v.ideal hp := by
  have nd : ¬ v.p ∣ m := by
    intro k
    have d := dvd_pow_self v.p hr.ne'
    rw [e, Nat.dvd_add_right k] at d
    exact hp.not_dvd_one d
  intro mem
  have lt : v.abs m < 1 := by simpa using AlgebraicPrime.mem_ideal.mp mem
  exact lt.ne (AlgebraicPrime.abs_natCast_eq_one hp nd)

theorem red_unit (hp : v.p.Prime) {a : 𝓞 Qbar} (ha : a ^ m = 1) (pos : 0 < m) :
    red v hp a ≠ 0 := by
  intro eq
  have t := congrArg (red v hp) ha
  rw [map_pow, eq, zero_pow pos.ne', map_one] at t
  exact zero_ne_one t

theorem red_not_one (hp : v.p.Prime) {a : 𝓞 Qbar} (ha : a ^ m = 1)
    (good : (m : 𝓞 Qbar) ∉ v.ideal hp) (ne : a ≠ 1) : red v hp a ≠ 1 := by
  intro e
  apply ne
  exact Weights.Field.unity_eq_of_sub_mem ha (one_pow m) good
    (Ideal.Quotient.eq.mp (e.trans (map_one _).symm))

theorem fix_unity (hp : v.p.Prime) (hr : 0 < r) (e : v.p ^ r = m + 1)
    (h : g ∈ slice (localGroup v hp) r) {a : 𝓞 Qbar} (ha : a ^ m = 1) :
    g • a = a := by
  apply Weights.Field.unity_eq_of_sub_mem _ ha (exponent_good hp hr e)
  · apply Ideal.Quotient.eq.mp
    change red v hp _ = red v hp a
    rw [red_power hp h, e, ← map_pow, pow_succ, ha, one_mul]
  · rw [← smul_pow', ha, smul_one]

theorem radical_action (hp : v.p.Prime) (hr : 0 < r) (e : v.p ^ r = m + 1)
    (mp : 0 < m) (h : g ∈ slice (localGroup v hp) r) {b d : 𝓞 Qbar}
    (fix : g • (b ^ m) = b ^ m) (unit : d ^ m = 1)
    (choice : red v hp (b ^ m) = red v hp d) : g • b = d * b := by
  have nz := red_unit hp unit mp
  have nb : red v hp b ≠ 0 := fun z => nz (by rw [← choice, map_pow, z, zero_pow mp.ne'])
  apply lift_root (v.ideal hp) (exponent_good hp hr e)
  · apply mt Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [map_mul]
    exact mul_ne_zero nz nb
  · rw [← smul_pow', fix, mul_pow, unit, one_mul]
  · change red v hp _ = red v hp _
    rw [red_power hp h, e, pow_succ, ← map_pow, choice, map_mul]

/-- A doubled degree cannot have the single nontrivial radical action
when the chosen base reduces only to 1 or the chosen root of unity. -/
theorem double_conflict (hp : v.p.Prime) (hr : 0 < r) (e : v.p ^ r = m + 1)
    (mp : 0 < m) (h : g ∈ slice (localGroup v hp) (↑(r + r : ℕ)))
    {b d : 𝓞 Qbar} (unit : d ^ m = 1) (ne : d ≠ 1)
    (choice : red v hp (b ^ m) = 1 ∨ red v hp (b ^ m) = red v hp d)
    (act : g • b = d * b) : False := by
  have nz := red_unit hp unit mp
  have nd := red_not_one hp unit (exponent_good hp hr e) ne
  have nb : red v hp b ≠ 0 := by
    intro z
    rw [map_pow, z, zero_pow mp.ne'] at choice
    exact choice.elim zero_ne_one nz.symm
  have E : v.p ^ (r + r) = m * (m + 2) + 1 := by rw [pow_add, e]; ring
  have a := red_power hp h b
  rw [act, map_mul, E, pow_succ, pow_mul, ← map_pow] at a
  have res := mul_right_cancel₀ nb a
  rcases choice with one | two
  · rw [one, one_pow] at res
    exact nd res
  · have k := congrArg (red v hp) unit
    rw [map_pow, map_one] at k
    rw [two, pow_add, k, one_mul, sq] at res
    exact nd (mul_left_cancel₀ nz (res.symm.trans (mul_one _).symm))

def testValue (a d : 𝓞 Qbar) (m : ℕ) := 1 + (d - 1) * a ^ m

theorem low_value (hp : v.p.Prime) {a d : 𝓞 Qbar}
    (mp : 0 < m) (ha : a ∈ v.ideal hp) : red v hp (testValue a d m) = 1 := by
  have z : red v hp a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
  rw [testValue, map_add, map_one, map_mul, map_pow, z, zero_pow mp.ne', mul_zero, add_zero]

theorem high_value (hp : v.p.Prime) {a d : 𝓞 Qbar}
    (e : v.p ^ r = m + 1) (fix : ∀ σ : GalQ, σ ^ r • a = a) (ha : a ∉ v.ideal hp) :
    red v hp (testValue a d m) = red v hp d := by
  rw [testValue, map_add, map_one, map_mul, map_sub, map_one, map_pow, red_binary hp e fix ha]
  ring

def Somewhere (p j : ℕ) (σ : GalQ) :=
  ∃ u : AlgebraicPrime, u.p = p ∧ ∃ hp : u.p.Prime, σ ∈ slice (localGroup u hp) j

theorem not_mixed {x y : GalQ} (hx : v.IsFrob x) (hy : w.IsFrob y) (eq : w.p = v.p)
    {a : 𝓞 Qbar} (hv : a ∉ v.ideal hx.1) (hw : a ∈ w.ideal hy.1) :
    ∃ r : ℕ, 2 ≤ r ∧ ¬ Somewhere v.p (r + r) (x ^ r * y ^ r) := by
  obtain ⟨r, hr, fix⟩ := common_power a
  refine ⟨r, hr, ?_⟩
  have er : 0 < r := by omega
  have large : 2 < v.p ^ r := by
    have n := hx.1.two_le
    have k := Nat.pow_le_pow_right (show 0 < v.p by omega) hr
    rw [sq] at k
    nlinarith
  obtain ⟨m, e, big⟩ : ∃ m : ℕ, v.p ^ r = m + 1 ∧ 1 < m := ⟨v.p ^ r - 1, by omega, by omega⟩
  have pos : 0 < m := by omega
  have : NeZero m := ⟨pos.ne'⟩
  obtain ⟨ζ, root⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qbar m
  let d : 𝓞 Qbar := ⟨ζ, root.isIntegral pos⟩
  have hd : d ^ m = 1 := RingOfIntegers.ext root.pow_eq_one
  have ne : d ≠ 1 := fun k => root.ne_one big (RingOfIntegers.ext_iff.mp k)
  obtain ⟨β, be⟩ := IsAlgClosed.exists_pow_nat_eq (testValue a d m).val pos
  let b : 𝓞 Qbar := ⟨β, IsIntegral.of_pow pos (be.symm ▸ (testValue a d m).property)⟩
  have power : b ^ m = testValue a d m := RingOfIntegers.ext be
  have xs : x ^ r ∈ slice (localGroup v hx.1) r := by
    simpa using slice_pow ((local_first hx.1).mpr hx) r
  have ys : y ^ r ∈ slice (localGroup w hy.1) r := by
    simpa using slice_pow ((local_first hy.1).mpr hy) r
  have stable (g : GalQ) (h : g ^ r • d = d) : g ^ r • (b ^ m) = b ^ m := by
    rw [power, testValue, smul_add, smul_one, smul_mul', smul_sub, h, smul_one, smul_pow', fix]
  have ew : w.p ^ r = m + 1 := by rw [eq, e]
  have ax : x ^ r • b = d * b :=
    radical_action hx.1 er e pos xs (stable x (fix_unity hx.1 er e xs hd)) hd
      (power.symm ▸ high_value hx.1 e fix hv)
  have ay : y ^ r • b = 1 * b :=
    radical_action hy.1 er ew pos ys (stable y (fix_unity hy.1 er ew ys hd)) (one_pow _)
      (by rw [power, low_value hy.1 pos hw, map_one])
  rintro ⟨u, eu, hu, h⟩
  have E : u.p ^ r = m + 1 := by rw [eu, e]
  refine double_conflict hu er E pos h hd ne (b := b) ?_ ?_
  · rw [power]
    by_cases m : a ∈ u.ideal hu
    · exact Or.inl (low_value hu pos m)
    · exact Or.inr (high_value hu E fix m)
  · rw [mul_smul, ay, one_mul, ax]

/-- The test uses only the two possible orders of a product of equal
positive powers. The exponent is allowed to depend on the two places. -/
theorem same_frob_place {D : Returns GalQ} {x y : GalQ}
    (hx : v.IsFrob x) (hy : w.IsFrob y) (eq : w.p = v.p)
    (mx : x ∈ slice D 1) (my : y ∈ slice D 1)
    (law : ∀ j : ℕ, 0 < j → ∀ g ∈ slice D j, Somewhere v.p j g) :
    v = w := by
  have mix {a b : GalQ} (ma : a ∈ slice D 1) (mb : b ∈ slice D 1)
      (r : ℕ) (hr : 2 ≤ r) : Somewhere v.p (r + r) (a ^ r * b ^ r) :=
    law _ (by omega) _ (by simpa using slice_mul (slice_pow ma r) (slice_pow mb r))
  apply AlgebraicPrime.ext_ideal hx.1 eq
  intro a ha
  let z : 𝓞 Qbar := ⟨a, ha⟩
  change z ∈ v.ideal hx.1 ↔ z ∈ w.ideal hy.1
  constructor
  · intro k
    by_contra n
    obtain ⟨r, hr, bad⟩ := not_mixed hy hx eq.symm n k
    rw [eq] at bad
    exact bad (mix my mx r hr)
  · intro k
    by_contra n
    obtain ⟨r, hr, bad⟩ := not_mixed hx hy eq n k
    exact bad (mix mx my r hr)

end ReturnComparison.Gaussian
