import Comparison

/-! Comparing an independently supplied mark with the reconstructed one.
Congruence modulo the normal closure of inertia loses information. -/

set_option autoImplicit false
namespace ReturnComparison
open Set
noncomputable section

variable {G W : Type} [Group G] [TopologicalSpace G] [MulAction G W]
  (L : LocalData G W) {w v : W}

theorem fixed_mark (sep : Separates G) (hv : IsCompact (slice (L.S v) 1))
    (clocks : ∀ t : Level G, ∃ m : Clock t (slice (L.S w) 1) (slice (L.S v) 1), Finite m.C)
    (f : G) (hf : f ∈ slice (L.S w) 1) (fix : f • v = v) : w = v := by
  apply unique_place L (j := 1) one_pos hf
  change f ∈ slice (L.S v) 1
  by_contra bad
  obtain ⟨t, ht⟩ := separate_compact sep hv bad
  obtain ⟨m, fin⟩ := clocks t
  let c : Level G := { Q := m.C, q := m.c, fibre := m.fibre }
  obtain ⟨s, hs⟩ := L.first v
  obtain ⟨n,u,hu,e⟩ := L.residue (t.pair c) v s f hs fix
  have e₁ : t.q f = t.q (s^n*u) := congrArg Prod.fst e
  have e₂ : m.c f = m.c (s^n*u) := congrArg Prod.snd e
  have cu : m.c u = 1 := by
    have h := m.onY _ (from_inertia hs hu)
    rwa [map_mul, m.onY _ hs, mul_eq_left] at h
  rw [m.onX _ hf, map_mul, map_zpow, m.onY _ hs, cu, mul_one] at e₂
  have sn := m.kills (n-1) (by rw [zpow_sub, zpow_one, ← e₂, mul_inv_cancel]) (t.q s)
  rw [zpow_sub, zpow_one, mul_inv_eq_one] at sn
  apply ht (s*u) (from_inertia hs hu)
  rw [e₁, map_mul, map_zpow, sn, map_mul]

/-- A quotient test models a mark only up to an orbit of the kernel. -/
def weakMark {Q : Type} [Group Q] (q : G →* Q) (f : G) (v : W) : Prop :=
  ∃ a ∈ slice (L.S v) 1, q a = q f

theorem weakMark_twist {Q : Type} [Group Q] (q : G →* Q) {n f : G} (hn : n ∈ q.ker) :
    weakMark L q f (n • w) ↔ weakMark L q f w := by
  have pass (x : G) (hx : x ∈ q.ker) (u : W) (h : weakMark L q f u) :
      weakMark L q f (x • u) := by
    obtain ⟨a, ha, ea⟩ := h
    exact ⟨_, L.equivariant u x 1 a ha, by simp [MonoidHom.mem_ker.mp hx, ea]⟩
  exact ⟨fun h => by simpa using pass _ (q.ker.inv_mem hn) _ h, pass _ hn _⟩

/-- If two marks can be separated by a character trivial on the forgotten
subgroup, equal first returns modulo that subgroup are impossible. -/
theorem separates_weak {Q : Type} [Group Q] (q : G →* Q)
    (m : Marker L.S w v 1) (le : q.ker ≤ m.N)
    (kill : ∀ z ∈ q.ker, m.read z = 1) {f : G} (hf : f ∈ slice (L.S w) 1) :
    ¬ weakMark L q f v := by
  rintro ⟨a,ha,e⟩
  have ker : f^m.r * (a^m.r)⁻¹ ∈ q.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow, map_pow, e, mul_inv_cancel]
  have eq := m.mul (le ker) (m.power_mem a)
  rw [inv_mul_cancel_right, kill _ ker, one_mul, m.atLeft _ (slice_pow hf m.r) (m.power_mem f),
    m.atRight _ (slice_pow ha m.r) (m.power_mem a)] at eq
  exact m.ne eq

def sameKernelOrbit {Q : Type} [Group Q] (q : G →* Q) (w v : W) : Prop :=
  ∃ n ∈ q.ker, n • w = v

theorem weakMark_iff {Q : Type} [Group Q] (q : G →* Q)
    (distinguish : ¬ sameKernelOrbit q w v →
      ∃ m : Marker L.S w v 1, q.ker ≤ m.N ∧ ∀ z ∈ q.ker, m.read z = 1)
    {f : G} (hf : f ∈ slice (L.S w) 1) :
    weakMark L q f v ↔ sameKernelOrbit q w v := by
  constructor
  · intro h
    by_contra bad
    obtain ⟨m,le,kill⟩ := distinguish bad
    exact separates_weak L q m le kill hf h
  · rintro ⟨n,hn,rfl⟩
    exact (weakMark_twist L q hn).mpr ⟨f,hf,rfl⟩

end
end ReturnComparison
