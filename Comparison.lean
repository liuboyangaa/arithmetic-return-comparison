import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Group.Compact
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Group

/-!
# Reconstructing a marked return group

This file treats the geometry after projection to time and the absolute
Galois group. The input facts about each source are explicit hypotheses.
No file of either source repository is imported.

The first step distinguishes conjugacy classes using cyclic coset tests
with an auxiliary abelian character. The second localizes all the returns
at one place. The third recovers the full inertia by a finite counting
argument. The last part compares the resulting homogeneous spaces.
-/

set_option autoImplicit false
namespace ReturnComparison
open Set
open scoped Topology
noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G]

/-- A finite observation, with discrete target topology expressed by open fibres. -/
structure Level (G : Type) [Group G] [TopologicalSpace G] where
  Q : Type
  [grp : Group Q]
  [fin : Finite Q]
  q : G →* Q
  fibre : ∀ b, IsOpen {g | q g = b}

attribute [instance] Level.grp Level.fin

def Separates (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ x y : G, x ≠ y → ∃ t : Level G, t.q x ≠ t.q y

def Level.pair (t u : Level G) : Level G where
  Q := t.Q × u.Q
  q := t.q.prod u.q
  fibre b := by
    convert (t.fibre b.1).inter (u.fibre b.2) using 1
    ext x
    exact Prod.ext_iff

/-- Point separation by finite levels implies separation from a compact set. -/
theorem separate_compact (sep : Separates G) {x : G} {C : Set G}
    (k : IsCompact C) (h : x ∉ C) : ∃ t : Level G, ∀ y ∈ C, t.q x ≠ t.q y := by
  let p : Set G → Prop := fun s => ∃ t : Level G, ∀ y ∈ s, t.q x ≠ t.q y
  refine k.induction_on (p := p) ?_ ?_ ?_ ?_
  · exact ⟨⟨Unit, 1, fun b => by simp [Subsingleton.elim b ()]⟩, by simp⟩
  · rintro s t sub ⟨l, hl⟩
    exact ⟨l, fun y hy => hl y (sub hy)⟩
  · rintro s t ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a.pair b, fun y hy e => ?_⟩
    rcases hy with hs | ht
    · exact ha y hs (congrArg Prod.fst e)
    · exact hb y ht (congrArg Prod.snd e)
  · intro y hy
    obtain ⟨t, ht⟩ := sep x y (by rintro rfl; exact h hy)
    exact ⟨_, mem_nhdsWithin_of_mem_nhds ((t.fibre (t.q y)).mem_nhds rfl),
      t, fun z hz e => ht (e.trans hz)⟩

/-- The support of a permutation trace on G/V is nonempty. -/
def Hits (X : Set G) (V : Subgroup G) : Prop :=
  ∃ x ∈ X, ∃ a : G, a * x * a⁻¹ ∈ V

/-- A common scalar observation whose order kills the whole finite level.
For slice j at p, use the cyclotomic character modulo p^(2*j*|Q|) - 1. -/
structure Clock (t : Level G) (X Y : Set G) where
  C : Type
  [comm : CommGroup C]
  c : G →* C
  fibre : ∀ b, IsOpen {g | c g = b}
  b : C
  onX : ∀ x ∈ X, c x = b
  onY : ∀ y ∈ Y, c y = b
  kills : ∀ n : ℤ, b ^ n = 1 → ∀ z : t.Q, z ^ n = 1

attribute [instance] Clock.comm

variable {X Y : Set G} {t : Level G}

def Clock.flip (m : Clock t X Y) : Clock t Y X :=
  { m with onX := m.onY, onY := m.onX }

def Clock.probe (m : Clock t X Y) (x : G) : Subgroup G :=
  (Subgroup.zpowers ((t.q x, m.c x) : t.Q × m.C)).comap (t.q.prod m.c)

theorem Clock.probe_open [IsTopologicalGroup G] (m : Clock t X Y) (x : G) :
    IsOpen (m.probe x : Set G) := by
  rw [isOpen_iff_forall_mem_open]
  intro g hg
  refine ⟨_, ?_, (t.fibre (t.q g)).inter (m.fibre (m.c g)), ⟨rfl, rfl⟩⟩
  intro y hy
  apply Subgroup.mem_comap.mpr
  have e : (t.q.prod m.c) y = (t.q.prod m.c) g := Prod.ext hy.1 hy.2
  rw [e]
  exact hg

theorem Clock.detect (m : Clock t X Y) {x : G} (hx : x ∈ X)
    (hit : Hits Y (m.probe x)) : ∃ y ∈ Y, ∃ a : G, t.q x = t.q (a * y * a⁻¹) := by
  obtain ⟨y, hy, a, ha⟩ := hit
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (Subgroup.mem_comap.mp ha)
  have fst : t.q x ^ n = t.q (a * y * a⁻¹) := by
    simpa using congrArg Prod.fst hn
  have snd : m.c x ^ n = m.c (a * y * a⁻¹) := by
    simpa using congrArg Prod.snd hn
  have bc : m.b ^ n = m.b := by
    simpa [m.onX x hx, m.onY y hy, mul_comm, mul_left_comm] using snd
  have h := m.kills (n - 1) (by rw [zpow_sub, zpow_one, bc, mul_inv_cancel]) (t.q x)
  rw [zpow_sub, zpow_one, mul_inv_eq_one] at h
  exact ⟨y, hy, a, h.symm.trans fst⟩

def saturation (X : Set G) : Set G :=
  {x | ∃ y ∈ X, ∃ a : G, x = a * y * a⁻¹}

theorem compact_saturation [IsTopologicalGroup G] [CompactSpace G]
    (k : IsCompact X) : IsCompact (saturation X) := by
  have e : saturation X = (fun z : G × G => z.2 * z.1 * z.2⁻¹) '' (X ×ˢ univ) := by
    ext x
    constructor
    · rintro ⟨y, hy, a, rfl⟩
      exact ⟨(y, a), ⟨hy, trivial⟩, rfl⟩
    · rintro ⟨⟨y, a⟩, ⟨hy, -⟩, rfl⟩
      exact ⟨y, hy, a, rfl⟩
  rw [e]
  exact (k.prod isCompact_univ).image (by fun_prop)

/-- The test interface concerns only positivity, not equality of measures. -/
structure TraceData (X Y : Set G) : Prop where
  compactX : IsCompact X
  compactY : IsCompact Y
  tests : ∀ V : Subgroup G, IsOpen (V : Set G) → (Hits X V ↔ Hits Y V)
  clocks : ∀ t : Level G, Nonempty (Clock t X Y)

theorem TraceData.flip (h : TraceData X Y) : TraceData Y X :=
  ⟨h.compactY, h.compactX, fun V ho => (h.tests V ho).symm,
    fun t => (h.clocks t).map Clock.flip⟩

theorem TraceData.recover [IsTopologicalGroup G] [CompactSpace G]
    (h : TraceData X Y) (sep : Separates G) : X ⊆ saturation Y := by
  intro x hx
  by_contra hn
  obtain ⟨l, hl⟩ := separate_compact sep (compact_saturation h.compactY) hn
  obtain ⟨m⟩ := h.clocks l
  have hit : Hits X (m.probe x) := by
    refine ⟨x, hx, 1, ?_⟩
    rw [one_mul, inv_one, mul_one]
    exact Subgroup.mem_zpowers _
  obtain ⟨y, hy, a, e⟩ := m.detect hx ((h.tests _ (m.probe_open x)).mp hit)
  exact hl _ ⟨y, hy, a, rfl⟩ e


/-- Jordan's derangement argument, in the form needed for the inertia image.
Surjectivity of the conjugation map from (Q/H) × H forces injectivity. -/
theorem no_proper_conjugate_cover {Q : Type} [Group Q] [Finite Q] (H : Subgroup Q)
    (cover : ∀ x : Q, ∃ a : Q, a * x * a⁻¹ ∈ H) : H = ⊤ := by
  classical
  let f : (Q ⧸ H) × H → Q := fun v => v.1.out * v.2.val * v.1.out⁻¹
  have surj : Function.Surjective f := by
    intro x
    obtain ⟨a, ha⟩ := cover x
    obtain ⟨b, hb⟩ := QuotientGroup.mk_out_eq_mul H a⁻¹
    refine ⟨(↑(a⁻¹), ⟨b.val⁻¹ * (a * x * a⁻¹) * b.val,
      H.mul_mem (H.mul_mem (H.inv_mem b.property) ha) b.property⟩), ?_⟩
    change ((↑(a⁻¹) : Q ⧸ H).out * _ * (↑(a⁻¹) : Q ⧸ H).out⁻¹) = x
    rw [hb]
    group
  let := Fintype.ofFinite Q
  let := Fintype.ofFinite (Q ⧸ H)
  let := Fintype.ofFinite H
  have inj := ((Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨surj, (Fintype.card_congr (Subgroup.groupEquivQuotientProdSubgroup (s := H))).symm⟩).1
  apply top_unique
  intro x _
  have e : ((↑(1 : Q) : Q ⧸ H), (1 : H)) = ((↑x : Q ⧸ H), (1 : H)) :=
    inj (by simp [f])
  simpa using (QuotientGroup.eq.mp (congrArg Prod.fst e) : (1 : Q)⁻¹ * x ∈ H)

/-- Integral time and a Galois label. -/
abbrev Tick (G : Type) := Multiplicative ℤ × G
abbrev Returns (G : Type) [Group G] := Subgroup (Tick G)

section Graded
omit [TopologicalSpace G]
variable {D B : Returns G} {i j : ℤ} {x y : G}

def slice (D : Returns G) (i : ℤ) : Set G := {x | (Multiplicative.ofAdd i, x) ∈ D}

def inertia (D : Returns G) : Subgroup G where
  carrier := slice D 0
  one_mem' := D.one_mem
  mul_mem' := fun hx hy => D.mul_mem hx hy
  inv_mem' := fun hx => D.inv_mem hx

theorem slice_mul (hx : x ∈ slice D i) (hy : y ∈ slice D j) : x*y ∈ slice D (i+j) :=
  D.mul_mem hx hy

theorem slice_inv (hx : x ∈ slice D i) : x⁻¹ ∈ slice D (-i) := D.inv_mem hx

theorem slice_pow (hx : x ∈ slice D i) (a : ℕ) : x^a ∈ slice D (a*i) := by
  have h := D.pow_mem hx a
  simpa [slice, ← ofAdd_nsmul, nsmul_eq_mul] using h

theorem first_zpow (hx : x ∈ slice D 1) (a : ℤ) : x^a ∈ slice D a := by
  have h := D.zpow_mem hx a
  simpa [slice, ← ofAdd_zsmul, zsmul_eq_mul] using h

theorem same_degree (hx : x ∈ slice D i) (hy : y ∈ slice D i) :
    x⁻¹ * y ∈ inertia D := by
  change _ ∈ slice D 0
  simpa using slice_mul (slice_inv hx) hy

theorem from_inertia (hx : x ∈ slice D i) (hy : y ∈ inertia D) :
    x*y ∈ slice D i := by
  simpa using slice_mul hx (show y ∈ slice D 0 from hy)

theorem generated (h : x ∈ slice D 1) (h' : x ∈ slice B 1)
    (le : inertia D ≤ inertia B) : D ≤ B := by
  rintro ⟨a, y⟩ hy
  change y ∈ slice B a.toAdd
  have m := le (same_degree (first_zpow h a.toAdd) (show y ∈ slice D a.toAdd from hy))
  simpa using from_inertia (first_zpow h' a.toAdd) m

theorem first_suffices (h : x ∈ slice D 1) (sub : slice D 1 ⊆ slice B 1) :
    D ≤ B := by
  apply generated h (sub h)
  intro u hu
  simpa using same_degree (sub h) (sub (from_inertia h hu))

end Graded

variable {W : Type} [MulAction G W]

/-- A local character on degree r*j, evaluated on its domain only.
The function can be extended arbitrarily outside this domain. A CRT
Kummer construction supplies these objects for two different places. -/
structure Marker (S : W → Returns G) (w v : W) (j : ℕ) where
  r : ℕ
  pos : 0 < r
  C : Type
  [grp : Group C]
  read : G → C
  d : C
  ne : d ≠ 1
  N : Subgroup G
  power_mem : ∀ z : G, z^r ∈ N
  mul : ∀ {x y : G}, x ∈ N → y ∈ N → read (x*y) = read x * read y
  atLeft : ∀ x ∈ slice (S w) ((r:ℤ)*j), x ∈ N → read x = d
  atRight : ∀ x ∈ slice (S v) ((r:ℤ)*j), x ∈ N → read x = 1
  binary : ∀ u, (∀ x ∈ slice (S u) ((r:ℤ)*j), x ∈ N → read x = d) ∨
                 (∀ x ∈ slice (S u) ((r:ℤ)*j), x ∈ N → read x = 1)

attribute [instance] Marker.grp

/-- Source-independent arithmetic properties of the local Weil groups.
The residue condition is only a finite-level statement. -/
structure LocalData (G W : Type) [Group G] [TopologicalSpace G] [MulAction G W] where
  S : W → Returns G
  first : ∀ w, (slice (S w) 1).Nonempty
  equivariant : ∀ (w : W) (a : G) (i : ℤ) (x : G), x ∈ slice (S w) i →
    a*x*a⁻¹ ∈ slice (S (a • w)) i
  markers : ∀ w v, w ≠ v → ∀ j : ℕ, 0 < j → Nonempty (Marker S w v j)
  residue : ∀ (t : Level G) (w : W) (f a : G), f ∈ slice (S w) 1 → a • w = w →
    ∃ n : ℤ, ∃ u ∈ inertia (S w), t.q a = t.q (f^n * u)

variable {D : Returns G} (L : LocalData G W) {w v : W} {x y : G}

/-- No positive-degree label can occur at two distinct places. -/
theorem unique_place {j : ℕ} (hj : 0 < j) (hx : x ∈ slice (L.S w) j)
    (hy : x ∈ slice (L.S v) j) : w = v := by
  by_contra ne
  obtain ⟨m⟩ := L.markers w v ne j hj
  exact m.ne ((m.atLeft _ (slice_pow hx m.r) (m.power_mem x)).symm.trans
    (m.atRight _ (slice_pow hy m.r) (m.power_mem x)))

/-- A mixed product of two first returns at distinct places violates
the binary character test at a suitable positive degree. -/
theorem same_place
    (localize : ∀ j : ℕ, 0 < j → ∀ z ∈ slice D j, ∃ u, z ∈ slice (L.S u) j)
    (hx : x ∈ slice D 1) (hy : y ∈ slice D 1)
    (hxw : x ∈ slice (L.S w) 1) (hyv : y ∈ slice (L.S v) 1) : w = v := by
  by_contra hn
  obtain ⟨m⟩ := L.markers w v hn 1 one_pos
  have hx' := slice_pow hxw m.r
  have hy' := slice_pow hyv m.r
  have xn := m.power_mem x
  have yn := m.power_mem y
  have e : m.read (x^m.r * y^m.r) = m.d := by
    rw [m.mul xn yn, m.atLeft _ hx' xn, m.atRight _ hy' yn, mul_one]
  obtain ⟨u, hu⟩ := localize (m.r + m.r) (add_pos m.pos m.pos) (x^m.r * y^m.r)
    (by simpa using slice_mul (slice_pow hx m.r) (slice_pow hy m.r))
  obtain ⟨s, hs⟩ := L.first u
  have hs' := slice_pow hs m.r
  have hz : (x^m.r * y^m.r) * (s^m.r)⁻¹ ∈ slice (L.S u) ((m.r:ℤ)*1) := by
    simpa using slice_mul hu (slice_inv hs')
  have sn := m.power_mem s
  have zn := m.N.mul_mem (m.N.mul_mem xn yn) (m.N.inv_mem sn)
  have he := m.mul zn sn
  rw [inv_mul_cancel_right, e] at he
  rcases m.binary u with all | all
  · rw [all _ hz zn, all _ hs' sn] at he
    exact m.ne (mul_eq_left.mp he.symm)
  · rw [all _ hz zn, all _ hs' sn, one_mul] at he
    exact m.ne he


/-- In every finite observation, the inertia of a localized group of
returns contains the full local inertia. The conjugator may initially
belong to the decomposition group. Remove its Frobenius power before
applying the finite counting lemma. -/
theorem inertia_at_level (t : Level G)
    (incl : D ≤ L.S w) (hf : (slice D 1).Nonempty)
    (cover : ∀ j : ℕ, 0 < j → slice (L.S w) j ⊆ saturation (slice D j)) :
    (inertia (L.S w)).map t.q ≤ (inertia D).map t.q := by
  obtain ⟨f, hf⟩ := hf
  let I := (inertia (L.S w)).map t.q
  let H := (inertia D).map t.q
  suffices (H.subgroupOf I) = ⊤ by
    intro b hb
    exact (show (⟨b, hb⟩ : I) ∈ H.subgroupOf I by rw [this]; trivial)
  apply no_proper_conjugate_cover
  rintro ⟨b, hb⟩
  obtain ⟨i, hi, rfl⟩ := Subgroup.mem_map.mp hb
  let j := Nat.card t.Q
  have hj : 0 < j := Nat.card_pos
  have fj : f^j ∈ slice D j := by simpa using slice_pow hf j
  have sx := from_inertia (show f^j ∈ slice (L.S w) j from incl fj) hi
  obtain ⟨y, hy, a, ey⟩ := cover j hj sx
  have wa : a • w = w := unique_place L hj
    (L.equivariant w a j y (incl hy)) (ey ▸ sx)
  obtain ⟨n, u, hu, eu⟩ := L.residue t w f a⁻¹ (incl hf) (inv_smul_eq_iff.mpr wa.symm)
  refine ⟨⟨t.q u, Subgroup.mem_map.mpr ⟨u, hu, rfl⟩⟩, ?_⟩
  change (t.q u * t.q i * (t.q u)⁻¹) ∈ H
  have d := same_degree fj hy
  have fn := first_zpow hf n
  have hd : (f^n)⁻¹ * ((f^j)⁻¹ * y) * f^n ∈ inertia D := by
    change _ ∈ slice D 0
    simpa using slice_mul (from_inertia (slice_inv fn) d) fn
  have ey' : y = a⁻¹ * (f^j * i) * (a⁻¹)⁻¹ := by rw [ey]; group
  have kill : t.q (f ^ j) = 1 := by rw [map_pow]; exact pow_card_eq_one'
  apply Subgroup.mem_map.mpr
  refine ⟨_, hd, ?_⟩
  rw [ey']
  simp only [map_mul, map_inv, kill, inv_one, one_mul]
  rw [show (t.q a)⁻¹ = t.q (f^n) * t.q u by rw [← map_inv, eu, map_mul]]
  group


variable [IsTopologicalGroup G] [CompactSpace G]

/-- Recover the entire integral return group, including the degree-zero
part. No assumption on the cardinality of inertia is made. -/
theorem reconstruct (sep : Separates G) (w₀ : W)
    (k0 : IsCompact (inertia D : Set G)) (hf : (slice D 1).Nonempty)
    (test : ∀ j : ℕ, 0 < j → TraceData (slice D j) (slice (L.S w₀) j)) :
    ∃! w : W, D = L.S w := by
  have loc (j : ℕ) (hj : 0 < j) (z : G) (hz : z ∈ slice D j) :
      ∃ w : W, z ∈ slice (L.S w) j := by
    obtain ⟨y, hy, a, rfl⟩ := (test j hj).recover sep hz
    exact ⟨a • w₀, L.equivariant w₀ a j y hy⟩
  obtain ⟨f, h⟩ := hf
  obtain ⟨a, ha, b, e⟩ := (test 1 one_pos).recover sep (show f ∈ slice D 1 from h)
  let w := b • w₀
  have fw : f ∈ slice (L.S w) 1 := e.symm ▸ L.equivariant w₀ b 1 a ha
  have incl : D ≤ L.S w := by
    apply first_suffices h
    intro y hy
    obtain ⟨v, hv⟩ := loc 1 one_pos y hy
    rw [same_place L loc h hy fw hv]
    exact hv
  have cover (j : ℕ) (hj : 0 < j) : slice (L.S w) j ⊆ saturation (slice D j) := by
    intro y hy
    have hy' := L.equivariant w b⁻¹ j y hy
    rw [show b⁻¹ • w = w₀ by simp [w]] at hy'
    obtain ⟨x, hx, g, eg⟩ := (test j hj).flip.recover sep hy'
    refine ⟨x, hx, b*g, ?_⟩
    calc
      y = b * (b⁻¹ * y * (b⁻¹)⁻¹) * b⁻¹ := by group
      _ = _ := by rw [eg]; group
  have rev : inertia (L.S w) ≤ inertia D := by
    intro y hy
    by_contra bad
    obtain ⟨t, ht⟩ := separate_compact sep k0 bad
    have mem := inertia_at_level L t incl ⟨f,h⟩ cover (Subgroup.mem_map.mpr ⟨y,hy,rfl⟩)
    obtain ⟨z, hz, ez⟩ := Subgroup.mem_map.mp mem
    exact ht z hz ez.symm
  refine ⟨w, le_antisymm incl (generated fw h rev), ?_⟩
  intro u hu
  exact unique_place L (j := 1) one_pos (show f ∈ slice (L.S u) 1 by rw [← hu]; exact h) fw


section Geometry
open Topology Function

/-- Two quotient maps with the same fibres give a uniquely specified homeomorphism. -/
theorem same_fibres {U X Y : Type} [TopologicalSpace U] [TopologicalSpace X]
    [TopologicalSpace Y] {f : U → X} {g : U → Y}
    (hf : IsQuotientMap f) (hg : IsQuotientMap g)
    (eq : ∀ x y, f x = f y ↔ g x = g y) :
    ∃ E : X ≃ₜ Y, ∀ u, E (f u) = g u := by
  let F := g ∘ surjInv hf.surjective
  let H := f ∘ surjInv hg.surjective
  have e (u : U) : F (f u) = g u := (eq _ _).mp (surjInv_eq hf.surjective _)
  have e' (u : U) : H (g u) = f u := (eq _ _).mpr (surjInv_eq hg.surjective _)
  have i : LeftInverse H F := hf.surjective.forall.mpr (fun u => by rw [e, e'])
  have r : RightInverse H F := hg.surjective.forall.mpr (fun u => by rw [e', e])
  have cf : Continuous F := hf.continuous_iff.mpr (by rw [show F ∘ f = g from funext e]; exact hg.continuous)
  have ch : Continuous H := hg.continuous_iff.mpr (by rw [show H ∘ g = f from funext e']; exact hf.continuous)
  exact ⟨⟨⟨F, H, i, r⟩, cf, ch⟩, e⟩

variable {A B P : Type} [Group A] [Group B] [Group P]

/-- The relation on a marked homogeneous space after dividing out the
kernel of a motion projection. Stabilizers need not be normal. -/
abbrev reduced (q : A →* P) (H : Subgroup A) := (H.map q).comap q

theorem kernel_orbit (q : A →* P) (H : Subgroup A) (x y : A) :
    (↑x : A ⧸ reduced q H) = ↑y ↔
    ∃ k ∈ q.ker, (↑(k*x) : A ⧸ H) = ↑y := by
  rw [QuotientGroup.eq, reduced, Subgroup.mem_comap, Subgroup.mem_map]
  constructor
  · rintro ⟨h, hh, e⟩
    refine ⟨y*h⁻¹*x⁻¹, ?_, QuotientGroup.eq.mpr ?_⟩
    · rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, e, map_mul, map_inv]
      group
    · convert hh using 1
      group
  · rintro ⟨k, hk, h⟩
    refine ⟨_, QuotientGroup.eq.mp h, ?_⟩
    simp [MonoidHom.mem_ker.mp hk]

variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace P]

theorem reduce_orbit (q : A →* P) (hq : IsQuotientMap q) (H : Subgroup A)
    (J : Subgroup P) (e : H.map q = J) :
    ∃ E : (A ⧸ reduced q H) ≃ₜ (P ⧸ J), ∀ a : A, E ↑a = ↑(q a) := by
  subst J
  refine same_fibres (QuotientGroup.isQuotientMap_mk (reduced q H))
    ((QuotientGroup.isQuotientMap_mk (H.map q)).comp hq) ?_
  intro x y
  simp only [QuotientGroup.eq, reduced, Subgroup.mem_comap, map_mul, map_inv]

/-- A comparison is characterized by matching representatives with
identical observable motion. This also encodes equivariance. -/
def Intertwines (q : A →* P) (r : B →* P) (H : Subgroup A) (J : Subgroup B)
    (E : (A ⧸ reduced q H) ≃ₜ (B ⧸ reduced r J)) : Prop :=
  ∀ (a : A) (b : B), q a = r b → E ↑a = ↑b

theorem compare_orbits (q : A →* P) (r : B →* P) (hq : IsQuotientMap q)
    (hr : IsQuotientMap r) (H : Subgroup A) (J : Subgroup B) (e : H.map q = J.map r) :
    ∃! E : (A ⧸ reduced q H) ≃ₜ (B ⧸ reduced r J), Intertwines q r H J E := by
  obtain ⟨U, hU⟩ := reduce_orbit q hq H _ e
  obtain ⟨V, hV⟩ := reduce_orbit r hr J _ rfl
  have eq : Intertwines q r H J (U.trans V.symm) := by
    intro a b hab
    rw [Homeomorph.trans_apply, hU, hab, ← hV, V.symm_apply_apply]
  refine ⟨_, eq, ?_⟩
  intro E hE
  ext x
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, hb⟩ := hr.surjective (q a)
  exact (hE a b hb.symm).trans (eq a b hb.symm).symm

omit [TopologicalSpace P] in
theorem equivariance (q : A →* P) (r : B →* P) (hr : Surjective r)
    (H : Subgroup A) (J : Subgroup B)
    {E : (A ⧸ reduced q H) ≃ₜ (B ⧸ reduced r J)}
    (h : Intertwines q r H J E) (a : A) (b : B) (e : q a = r b)
    (x : A ⧸ reduced q H) : E (a • x) = b • E x := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨v, hv⟩ := hr (q u)
  rw [h u v hv.symm]
  exact h (a*u) (b*v) (by rw [map_mul, map_mul, e, hv])

end Geometry


section Time
open Topology

abbrev Motion (G : Type) := Multiplicative ℝ × G

/-- Scale integer degrees into actual time. -/
def scale (G : Type) [Group G] (T : ℝ) : Tick G →* Motion G where
  toFun z := (Multiplicative.ofAdd ((z.1.toAdd : ℝ) * T), z.2)
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp [add_mul]

theorem scale_injective (G : Type) [Group G] {T : ℝ} (hT : 0 < T) :
    Function.Injective (scale G T) := by
  rintro ⟨a, x⟩ ⟨b, y⟩ h
  have e : (a.toAdd : ℝ)*T = (b.toAdd : ℝ)*T := congrArg (fun z => z.1.toAdd) h
  have k : a.toAdd = b.toAdd := Int.cast_injective (mul_right_cancel₀ hT.ne' e)
  exact Prod.ext (congrArg Multiplicative.ofAdd k) (congrArg (fun z : Motion G => z.2) h)

def integralReturns {A : Type} [Group A] (q : A →* Motion G) (H : Subgroup A)
    (T : ℝ) : Returns G := (H.map q).comap (scale G T)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem read_slice {A : Type} [Group A] (q : A →* Motion G) (H : Subgroup A)
    (T : ℝ) (m : ℤ) (g : G) :
    g ∈ slice (integralReturns q H T) m ↔
    ∃ a ∈ H, (q a).1.toAdd = (m:ℝ)*T ∧ (q a).2 = g := by
  constructor
  · rintro ⟨a, ha, e⟩
    exact ⟨a, ha, congrArg (fun z => z.1.toAdd) e, congrArg Prod.snd e⟩
  · rintro ⟨a, ha, ht, hg⟩
    exact ⟨a, ha, Prod.ext (congrArg Multiplicative.ofAdd ht) hg⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem reassemble {A : Type} [Group A] (q : A →* Motion G) (H : Subgroup A) (T : ℝ)
    (periods : ∀ a ∈ H, ∃ n : ℤ, (q a).1.toAdd = (n:ℝ)*T) :
    (integralReturns q H T).map (scale G T) = H.map q := by
  apply le_antisymm
  · rintro z ⟨x, hx, rfl⟩
    exact hx
  · rintro z ⟨a, ha, rfl⟩
    obtain ⟨m, hm⟩ := periods a ha
    exact ⟨(Multiplicative.ofAdd m, (q a).2), (read_slice q H T m _).mpr ⟨a, ha, hm, rfl⟩,
      Prod.ext (congrArg Multiplicative.ofAdd hm.symm) rfl⟩

/-- A source motion group and a closed orbit stabilizer, recorded only
through the data used by the comparison. -/
structure Marked (G : Type) [Group G] [TopologicalSpace G] (T : ℝ) where
  A : Type
  [grp : Group A]
  [top : TopologicalSpace A]
  q : A →* Motion G
  quotientMap : IsQuotientMap q
  H : Subgroup A
  periods : ∀ a ∈ H, ∃ n : ℤ, (q a).1.toAdd = (n:ℝ)*T
  first : ∃ a ∈ H, (q a).1.toAdd = T
  compact : ∀ t : ℝ, IsCompact {a | a ∈ H ∧ (q a).1.toAdd = t}

attribute [instance] Marked.grp Marked.top

variable {T : ℝ}

abbrev Marked.returns (M : Marked G T) := integralReturns M.q M.H T
abbrev Marked.orbit (M : Marked G T) := M.A ⧸ reduced M.q M.H

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem Marked.compact_slice (M : Marked G T) (m : ℤ) : IsCompact (slice M.returns m) := by
  have e : slice M.returns m = (fun a => (M.q a).2) '' {a | a ∈ M.H ∧ (M.q a).1.toAdd = (m:ℝ)*T} := by
    ext g
    rw [read_slice]
    exact ⟨fun ⟨a,h,t,b⟩ => ⟨a,⟨h,t⟩,b⟩, fun ⟨a,⟨h,t⟩,b⟩ => ⟨a,h,t,b⟩⟩
  rw [e]
  exact (M.compact _).image M.quotientMap.continuous.snd

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem Marked.first_label (M : Marked G T) : (slice M.returns 1).Nonempty := by
  obtain ⟨u, hu, e⟩ := M.first
  exact ⟨_, (read_slice M.q M.H T 1 _).mpr ⟨u, hu, by simpa using e, rfl⟩⟩

/-- The output already identifies all integer slices simultaneously, so
no inverse limit of independently chosen conjugators is required. -/
theorem marked_comparison (sep : Separates G) (w₀ : W) (M : Marked G T)
    (test : ∀ j : ℕ, 0 < j → TraceData (slice M.returns j) (slice (L.S w₀) j))
    (N : W → Marked G T) (tensor : ∀ w, (N w).returns = L.S w) :
    ∃ w, (∀ v, M.returns = L.S v ↔ v = w) ∧
      M.H.map M.q = (N w).H.map (N w).q ∧
      ∃! E : M.orbit ≃ₜ (N w).orbit, Intertwines M.q (N w).q M.H (N w).H E := by
  obtain ⟨w, hw, unique⟩ := reconstruct L sep w₀ (M.compact_slice 0) M.first_label test
  have e : M.H.map M.q = (N w).H.map (N w).q := by
    rw [← reassemble M.q M.H T M.periods, ← reassemble (N w).q (N w).H T (N w).periods]
    exact congrArg (fun D : Returns G => D.map (scale G T)) (hw.trans (tensor w).symm)
  exact ⟨w, fun v => ⟨unique v, fun h => h.symm ▸ hw⟩, e,
    compare_orbits M.q (N w).q M.quotientMap (N w).quotientMap M.H (N w).H e⟩

theorem scale_frobenius {p s : ℝ} (hp : 1 < p) (hs : 0 < s) (j : ℤ) :
    Real.log (p^j*s) = Real.log s + (j:ℝ)*Real.log p := by
  rw [Real.log_mul (zpow_ne_zero _ (zero_lt_one.trans hp).ne') hs.ne', Real.log_zpow, add_comm]

end Time


end
end ReturnComparison
