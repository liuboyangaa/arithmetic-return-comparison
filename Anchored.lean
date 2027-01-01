import TraceBridge

/-! Recovery with an independently supplied place. The hypotheses concern
the first slice, tests in one direction along cofinal degrees, and the
local reference group alone. They do not use the family of markers. -/
set_option autoImplicit false

namespace ReturnComparison
noncomputable section
open Set
variable {G : Type} [Group G] [TopologicalSpace G] {D S : Returns G}

/-- Only the local target is used in these two conditions. -/
def LocalConjugators (S : Returns G) : Prop :=
  ∀ (t : Level G) (j : ℕ), 0 < j → ∀ x ∈ slice S j, ∀ a : G,
    a * x * a⁻¹ ∈ slice S j → ∀ f ∈ slice S 1,
      ∃ n : ℤ, ∃ u ∈ inertia S, t.q a = t.q (f ^ n * u)

def LocalClocks (S : Returns G) : Prop :=
  ∀ (t : Level G) (j : ℕ), 0 < j → Nonempty (Clock t (slice S j) (slice S j))

/-- One positive degree per finite quotient suffices. -/
def CofinalHits (D S : Returns G) : Prop :=
  ∀ t : Level G, ∃ j : ℕ, 0 < j ∧ Nat.card t.Q ∣ j ∧
    ∀ U : Subgroup G, IsOpen (U : Set G) → Hits (slice S j) U → Hits (slice D j) U

theorem cofinal_full_level (t : Level G) (j : ℕ) (hj : 0 < j)
    (div : Nat.card t.Q ∣ j) (incl : D ≤ S) (hf : (slice D 1).Nonempty)
    (localize : LocalConjugators S) (cover : slice S j ⊆ saturation (slice D j)) :
    (inertia S).map t.q ≤ (inertia D).map t.q := by
  obtain ⟨f, hf⟩ := hf
  let I := (inertia S).map t.q
  let H := (inertia D).map t.q
  suffices (H.subgroupOf I) = ⊤ by
    intro b hb
    exact (show (⟨b, hb⟩ : I) ∈ H.subgroupOf I by rw [this]; trivial)
  apply no_proper_conjugate_cover
  rintro ⟨b, hb⟩
  obtain ⟨i, hi, rfl⟩ := Subgroup.mem_map.mp hb
  have fj : f ^ j ∈ slice D j := by simpa using slice_pow hf j
  have sx := from_inertia (show f ^ j ∈ slice S j from incl fj) hi
  obtain ⟨y, hy, a, ey⟩ := cover sx
  have ey' : y = a⁻¹ * (f ^ j * i) * (a⁻¹)⁻¹ := by rw [ey]; group
  obtain ⟨n, u, hu, eu⟩ := localize t j hj _ sx a⁻¹
    (ey' ▸ (show y ∈ slice S j from incl hy)) f (incl hf)
  refine ⟨⟨t.q u, Subgroup.mem_map.mpr ⟨u, hu, rfl⟩⟩, ?_⟩
  change t.q u * t.q i * (t.q u)⁻¹ ∈ H
  have fn := first_zpow hf n
  have hd : (f ^ n)⁻¹ * ((f ^ j)⁻¹ * y) * f ^ n ∈ inertia D := by
    change _ ∈ slice D 0
    simpa using slice_mul (from_inertia (slice_inv fn) (same_degree fj hy)) fn
  have kill : t.q (f ^ j) = 1 := by
    obtain ⟨k, rfl⟩ := div
    rw [map_pow, pow_mul, pow_card_eq_one', one_pow]
  refine Subgroup.mem_map.mpr ⟨_, hd, ?_⟩
  rw [ey']
  simp only [map_mul, map_inv, kill, inv_one, one_mul]
  rw [show (t.q a)⁻¹ = t.q (f ^ n) * t.q u by rw [← map_inv, eu, map_mul]]
  group

variable [IsTopologicalGroup G] [CompactSpace G]

theorem recover_selected (sep : Separates G) (hf : (slice D 1).Nonempty)
    (inc : slice D 1 ⊆ slice S 1) (k : ∀ j : ℤ, IsCompact (slice D j))
    (clocks : LocalClocks S) (localize : LocalConjugators S)
    (hits : CofinalHits D S) : D = S := by
  obtain ⟨f, h⟩ := hf
  have incl := first_suffices h inc
  refine le_antisymm incl (generated (inc h) h ?_)
  intro z hz
  by_contra bad
  obtain ⟨t, ht⟩ := separate_compact sep (k 0) bad
  obtain ⟨j, pos, div, test⟩ := hits t
  have cover : slice S j ⊆ saturation (slice D j) := by
    intro x hx
    by_contra hn
    obtain ⟨l, hl⟩ := separate_compact sep (compact_saturation (k j)) hn
    obtain ⟨c⟩ := clocks l j pos
    let m : Clock l (slice S j) (slice D j) :=
      { c with onY := fun y hy => c.onY y (incl hy) }
    have hit : Hits (slice S j) (m.probe x) := by
      refine ⟨x, hx, 1, ?_⟩
      rw [one_mul, inv_one, mul_one]
      exact Subgroup.mem_zpowers _
    obtain ⟨y, hy, a, e⟩ := m.detect hx (test _ (m.probe_open x) hit)
    exact hl _ ⟨y, hy, a, rfl⟩ e
  have mem := cofinal_full_level t j pos div incl ⟨f,h⟩ localize cover
    (Subgroup.mem_map.mpr ⟨z,hz,rfl⟩)
  obtain ⟨y, hy, ey⟩ := Subgroup.mem_map.mp mem
  exact ht y hy ey.symm

theorem selected_comparison {T : ℝ} (sep : Separates G) (M N : Marked G T)
    (inc : slice M.returns 1 ⊆ slice N.returns 1)
    (clocks : LocalClocks N.returns) (localize : LocalConjugators N.returns)
    (hits : CofinalHits M.returns N.returns) :
    M.returns = N.returns ∧ M.H.map M.q = N.H.map N.q ∧
      ∃! E : M.orbit ≃ₜ N.orbit, Intertwines M.q N.q M.H N.H E := by
  have r := recover_selected sep M.first_label inc M.compact_slice clocks localize hits
  have e : M.H.map M.q = N.H.map N.q := by
    rw [← reassemble M.q M.H T M.periods, ← reassemble N.q N.H T N.periods]
    exact congrArg (fun B : Returns G => B.map (scale G T)) r
  exact ⟨r, e, compare_orbits M.q N.q M.quotientMap N.quotientMap M.H N.H e⟩

end
end ReturnComparison
