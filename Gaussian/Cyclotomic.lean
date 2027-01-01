import Gaussian.Local

/-! The scalar tests are consequences of the original absolute Frobenius
predicate. In particular no unramifiedness of a test cover is required. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory NumberField

variable {v : AlgebraicPrime} {g : GalQ} {m j : ℕ} {ζ : Qbar}

theorem character_open [NeZero m] (root : IsPrimitiveRoot ζ m) (b : (ZMod m)ˣ) :
    IsOpen {a : GalQ | root.autToPow ℚ a = b} := by
  rw [isOpen_iff_forall_mem_open]
  intro a ha
  refine ⟨_, fun δ h => ?_, (stabilizer_isOpen_of_isIntegral (K := ℚ) ζ).preimage
    (f := (a⁻¹ * ·)) (by fun_prop), by simp⟩
  have e : δ ζ = a ζ := a.symm_apply_eq.mp h
  refine Eq.trans ?_ (show root.autToPow ℚ a = b from ha)
  apply Units.ext
  apply ZMod.val_injective
  apply root.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [root.autToPow_spec ℚ, root.autToPow_spec ℚ, e]

theorem frob_character [NeZero m] (root : IsPrimitiveRoot ζ m)
    (nd : ¬ v.p ∣ m) (h : v.IsFrob g) :
    (root.autToPow ℚ g).val = (v.p : ZMod m) := by
  let z : 𝓞 Qbar := ⟨ζ, root.isIntegral (NeZero.pos _)⟩
  have hz : z ^ m = 1 := RingOfIntegers.ext root.1
  have hm : (m : 𝓞 Qbar) ∉ v.ideal h.1 := by
    intro mem
    have lt : v.abs m < 1 := by simpa using (AlgebraicPrime.mem_ideal.mp mem)
    exact lt.ne (AlgebraicPrime.abs_natCast_eq_one h.1 nd)
  have eq : g ζ = ζ ^ v.p := RingOfIntegers.ext_iff.mp
    (Weights.Field.unity_eq_of_sub_mem (x := g • z) (y := z ^ v.p)
      (by rw [← smul_pow', hz, smul_one]) (by rw [pow_right_comm, hz, one_pow]) hm
      (h.2 ζ z.2))
  have hh := ((root.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq).mp
    ((root.autToPow_spec ℚ g).trans eq)
  rw [← root.eq_orderOf, ← ZMod.natCast_eq_natCast_iff] at hh
  simpa using hh

theorem slice_character [NeZero m] (hp : v.p.Prime) (root : IsPrimitiveRoot ζ m)
    (nd : ¬ v.p ∣ m) (h : g ∈ slice (localGroup v hp) j) :
    (root.autToPow ℚ g).val = (v.p : ZMod m) ^ j := by
  let c := root.autToPow ℚ
  have F := AlgebraicPrime.isFrob_frob hp
  have ff := (local_first hp).mpr F
  have hi := same_degree (first_zpow ff j) h
  have hy := frob_character root nd ((local_first hp).mp (from_inertia ff hi))
  have eq : c v.frob * c ((v.frob ^ (j : ℤ))⁻¹ * g) = c v.frob := by
    rw [← map_mul]
    exact Units.ext (hy.trans (frob_character root nd F).symm)
  have one := mul_left_cancel (eq.trans (mul_one _).symm)
  rw [map_mul, map_inv, inv_mul_eq_one, zpow_natCast, map_pow] at one
  change (c g).val = _
  rw [← one, Units.val_pow_eq_pow_val, show (c v.frob).val = _ from frob_character root nd F]

theorem observation (hp : v.p.Prime) (pos : 0 < j) (d : ℕ) (hd : 0 < d) :
    ∃ c : GalQ →* (ZMod ((v.p ^ j) ^ (2 * d) - 1))ˣ,
      (∀ b, IsOpen {a | c a = b}) ∧
      ∀ g ∈ slice (localGroup v hp) j, (c g).val = (v.p : ZMod _) ^ j := by
  let q := (v.p ^ j) ^ (2*d)
  have n : 2 * d ≠ 0 := by omega
  have big : 1 < q := Nat.one_lt_pow n (Nat.one_lt_pow pos.ne' hp.one_lt)
  have : NeZero (q - 1) := ⟨by omega⟩
  have nd : ¬ v.p ∣ q - 1 := by
    intro bad
    have l : v.p ∣ q := (dvd_pow_self _ pos.ne').trans (dvd_pow_self _ n)
    have := Nat.dvd_sub l bad
    rw [Nat.sub_sub_self big.le] at this
    exact hp.not_dvd_one this
  obtain ⟨x, root⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qbar (q - 1)
  exact ⟨root.autToPow ℚ, character_open root, fun _ h => slice_character hp root nd h⟩

theorem positive_ne_one (hp : v.p.Prime) (pos : 0 < j)
    (h : g ∈ slice (localGroup v hp) j) : g ≠ 1 := by
  obtain ⟨c, _, val⟩ := observation hp pos 1 one_pos
  have e := clock_order (Nat.one_lt_pow pos.ne' hp.one_lt)
    (show 0 < 2 * 1 by decide) (c g) (by simpa using val _ h)
  rintro rfl
  simp at e

theorem local_clocks (hp : v.p.Prime) : LocalClocks (localGroup v hp) := by
  intro t j pos
  obtain ⟨c, op, val⟩ := observation hp pos (Nat.card t.Q) Nat.card_pos
  have f : v.frob ^ j ∈ slice (localGroup v hp) j := by
    simpa using slice_pow ((local_first hp).mpr (AlgebraicPrime.isFrob_frob hp)) j
  have e : ∀ g ∈ slice (localGroup v hp) j, c g = c (v.frob ^ j) :=
    fun g h => Units.ext ((val g h).trans (val _ f).symm)
  refine ⟨{ C := _, c := c, fibre := op, b := c (v.frob ^ j), onX := e, onY := e, kills := ?_ }⟩
  intro k hk z
  have div := clock_period hp.one_lt pos Nat.card_pos _ (val _ f) k hk
  exact orderOf_dvd_iff_zpow_eq_one.mp
    ((Int.natCast_dvd_natCast.mpr (orderOf_dvd_natCard z)).trans div)


theorem local_conjugators (hp : v.p.Prime) : LocalConjugators (localGroup v hp) := by
  intro t j pos x hx a hy f hf
  have h : (a * x * a⁻¹) • (a • v) = a • v := by
    simp only [mul_smul, inv_smul_smul, local_fixed hp hx]
  have fix := fixed_unique (positive_ne_one hp pos hy) h (local_fixed hp hy)
  obtain ⟨n, i, hi, e⟩ := residue_factor ((local_first hp).mp hf) a fix t
  exact ⟨n, i, (local_inertia hp).mpr hi, e⟩

/-- For an exact first mark the whole remaining comparison is equivalent
to a one-sided positivity test. It is enough to test one multiple of
the group order per finite observation. -/
theorem return_criterion (hp : v.p.Prime) (D : Returns GalQ)
    (first : (slice D 1).Nonempty) (sel : ∀ x ∈ slice D 1, v.IsFrob x)
    (k : ∀ n, IsCompact (slice D n)) :
    D = localGroup v hp ↔ CofinalHits D (localGroup v hp) := by
  refine ⟨fun e t => ?_, recover_selected levels_separate first
    (fun x hx => (local_first hp).mpr (sel x hx)) k (local_clocks hp) (local_conjugators hp)⟩
  exact ⟨Nat.card t.Q, Nat.card_pos, dvd_rfl, fun _ _ => e.symm ▸ id⟩

theorem group_of_first (hp : v.p.Prime) (S : Returns GalQ)
    (exactFirst : ∀ x, x ∈ slice S 1 ↔ v.IsFrob x) : S = localGroup v hp := by
  have f := AlgebraicPrime.isFrob_frob hp
  exact le_antisymm (first_suffices ((exactFirst _).mpr f)
    (fun x hx => (local_first hp).mpr ((exactFirst x).mp hx)))
    (first_suffices ((local_first hp).mpr f)
      (fun x hx => (exactFirst x).mpr ((local_first hp).mp hx)))

theorem orbit_comparison {T : ℝ} (hp : v.p.Prime) (M N : Marked GalQ T)
    (sel : ∀ x ∈ slice M.returns 1, v.IsFrob x)
    (tensor : ∀ x, x ∈ slice N.returns 1 ↔ v.IsFrob x)
    (hits : CofinalHits M.returns (localGroup v hp)) :
    M.returns = N.returns ∧ M.H.map M.q = N.H.map N.q ∧
      ∃! E : M.orbit ≃ₜ N.orbit, Intertwines M.q N.q M.H N.H E := by
  have h := group_of_first hp N.returns tensor
  refine selected_comparison levels_separate M N (fun x hx => (tensor _).mpr (sel x hx))
    ?_ ?_ ?_
  · rw [h]; exact local_clocks hp
  · rw [h]; exact local_conjugators hp
  · rwa [h]

end ReturnComparison.Gaussian
