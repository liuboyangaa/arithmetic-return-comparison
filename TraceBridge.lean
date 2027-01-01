import Covers
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! From measured permutation traces to the two tests in Comparison.
The mass need not be a point mass or a measure on the chosen stabilizer. -/

set_option autoImplicit false
namespace ReturnComparison
open Set Topology Filter MeasureTheory
noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G]
  {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z]
  {μ : Measure Z} {γ : Z → G} {X Y : Set G}

omit [Group G] [TopologicalSpace G] in
theorem support_const {C : Type} (c : G → C) (b : C)
    (fib : ∀ v, IsOpen {z | c (γ z) = v})
    (aeval : ∀ᵐ z ∂μ, c (γ z) = b) (sub : X ⊆ γ '' μ.support) :
    ∀ x ∈ X, c x = b := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := sub hx
  have p := (Measure.mem_support_iff_forall z).mp hz _ ((fib (c (γ z))).mem_nhds rfl)
  obtain ⟨w, e, e'⟩ := ((frequently_ae_mem_iff.mpr p.ne').and_eventually aeval).exists
  exact Eq.trans (Eq.symm e) e'

omit [TopologicalSpace G] in
theorem hits_saturated {V : Subgroup G} (sub : X ⊆ saturation Y) (hit : Hits X V) :
    Hits Y V := by
  obtain ⟨x, hx, a, ha⟩ := hit
  obtain ⟨y, hy, b, rfl⟩ := sub hx
  exact ⟨y, hy, a*b, by rw [mul_inv_rev]; simpa only [mul_assoc] using ha⟩

omit [TopologicalSpace G] in
/-- A two-sided support comparison, up to conjugation in one direction. -/
theorem positive_trace (sub : X ⊆ γ '' μ.support)
    (carry : ∀ᵐ z ∂μ, γ z ∈ saturation X)
    (V : Subgroup G) (T : Z → ℝ) (op : IsOpen (Function.support T))
    (nn : 0 ≤ T) (int : Integrable T μ)
    (det : ∀ z, T z ≠ 0 ↔ ∃ x : G ⧸ V, γ z • x = x) :
    0 < ∫ z, T z ∂μ ↔ Hits X V := by
  rw [integral_pos_iff_support_of_nonneg nn int]
  constructor
  · intro h
    obtain ⟨z, hz, hc⟩ := ((frequently_ae_mem_iff.mpr h.ne').and_eventually carry).exists
    apply hits_saturated (X := saturation X) Subset.rfl
    exact (hits_iff_fixed _ _).mpr ⟨_, hc, (det z).mp hz⟩
  · intro h
    obtain ⟨g,hg,x,hx⟩ := (hits_iff_fixed _ _).mp h
    obtain ⟨z,hz,rfl⟩ := sub hg
    exact (Measure.mem_support_iff_forall z).mp hz _ (op.mem_nhds ((det z).mpr ⟨x,hx⟩))

structure ScalarTest (t : Level G) (μ : Measure Z) (γ : Z → G) (Y : Set G) where
  C : Type
  [comm : CommGroup C]
  c : G →* C
  fibre : ∀ v, IsOpen {g | c g = v}
  b : C
  aeval : ∀ᵐ z ∂μ, c (γ z) = b
  classicalValue : ∀ y ∈ Y, c y = b
  period : ∀ n : ℤ, b^n = 1 → (Nat.card t.Q : ℤ) ∣ n

attribute [instance] ScalarTest.comm

def ScalarTest.clock {t : Level G} (a : ScalarTest t μ γ Y) (cont : Continuous γ)
    (sub : X ⊆ γ '' μ.support) : Clock t X Y where
  C := a.C
  c := a.c
  fibre := a.fibre
  b := a.b
  onX := support_const a.c a.b (fun v => (a.fibre v).preimage cont) a.aeval sub
  onY := a.classicalValue
  kills n hn z := by
    obtain ⟨k, rfl⟩ := a.period n hn
    rw [zpow_mul, zpow_natCast, pow_card_eq_one', one_zpow]

/-- Arithmetic input from the Dedekind local factors is just the nonvanishing
criterion for the integral. It is tested on inertia orbits, not raw sheets. -/
structure SliceInput (X : Set G) (S : Returns G) (j : ℤ) (μ : Measure Z) (γ : Z → G) where
  cont : Continuous γ
  support : X ⊆ γ '' μ.support
  carry : ∀ᵐ z ∂μ, γ z ∈ saturation X
  f : G
  first : f ∈ slice S 1
  scalar : ∀ t : Level G, Nonempty (ScalarTest t μ γ (slice S j))
  terms : ∀ V : Subgroup G, IsOpen (V : Set G) →
    ∃ T : Z → ℝ, IsOpen (Function.support T) ∧ 0 ≤ T ∧ Integrable T μ ∧
      (∀ z, T z ≠ 0 ↔ ∃ x : G ⧸ V, γ z • x = x) ∧
      (0 < ∫ z, T z ∂μ ↔
        ∃ z : Branch S (G ⧸ V), step (first_zpow first j) z = z)

theorem SliceInput.toTrace {S : Returns G} {j : ℤ} (h : SliceInput X S j μ γ)
    (kx : IsCompact X) (ky : IsCompact (slice S j)) : TraceData X (slice S j) where
  compactX := kx
  compactY := ky
  tests V op := by
    obtain ⟨T,hT,nn,int,det,terms⟩ := h.terms V op
    rw [← positive_trace h.support h.carry V T hT nn int det, terms, hit_iff_return h.first]
  clocks t := (h.scalar t).map fun a => a.clock h.cont h.support

variable [IsTopologicalGroup G] [CompactSpace G]
  {W : Type} [MulAction G W] {τ : ℝ}

/-- End-to-end implication from one measured family and one local family.
There are no choices of maps on individual finite covers among the assumptions. -/
theorem measured_comparison (L : LocalData G W) (sep : Separates G)
    (w₀ : W) (M : Marked G τ) (ν : ℕ → Measure Z) (γ : Z → G)
    (input : ∀ j : ℕ, 0 < j → Nonempty (SliceInput (slice M.returns j) (L.S w₀) j (ν j) γ))
    (N : W → Marked G τ) (tensor : ∀ w, (N w).returns = L.S w) :
    ∃ w, (∀ v, M.returns = L.S v ↔ v = w) ∧
      M.H.map M.q = (N w).H.map (N w).q ∧
      ∃! E : M.orbit ≃ₜ (N w).orbit, Intertwines M.q (N w).q M.H (N w).H E := by
  refine marked_comparison L sep w₀ M ?_ N tensor
  intro j pos
  obtain ⟨h⟩ := input j pos
  exact h.toTrace (M.compact_slice _) (by rw [← tensor]; exact (N _).compact_slice _)

end
end ReturnComparison
