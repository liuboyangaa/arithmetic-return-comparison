import Covers

/-!
# Recovering every natural map of inertia-orbit functors
We do not require the components to be injective, surjective or Frobenius
equivariant. All three properties will follow for arithmetic inertia.
-/

set_option autoImplicit false
namespace ReturnComparison
open Set
noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] {D B : Returns G}

/-- Finite continuous actions, with no chosen point or transitivity assumption. -/
structure Sheet (G : Type) [Group G] [TopologicalSpace G] where
  X : Type
  [fin : Finite X]
  [act : MulAction G X]
  fibres : ∀ x y : X, IsOpen {a : G | a • x = y}

attribute [instance] Sheet.act Sheet.fin

def Sheet.prod (T U : Sheet G) : Sheet G where
  X := T.X × U.X
  fibres x y := by
    convert (T.fibres x.1 y.1).inter (U.fibres x.2 y.2) using 1
    ext a
    exact Prod.ext_iff

def Sheet.orb (T : Sheet G) (x : T.X) : Sheet G where
  X := MulAction.orbit G x
  fibres y z := by
    convert T.fibres y.val z.val using 1
    ext a
    exact Subtype.ext_iff

def Sheet.regular (t : Level G) : Sheet G where
  X := t.Q
  act := MulAction.compHom t.Q t.q
  fibres x y := by
    convert t.fibre (y * x⁻¹) using 1
    ext a
    change t.q a * x = y ↔ t.q a = y * x⁻¹
    exact eq_mul_inv_iff_mul_eq.symm

/-- A natural transformation of the underlying orbit functors. -/
structure BranchMap (D B : Returns G) where
  app : ∀ T : Sheet G, Branch D T.X → Branch B T.X
  natural : ∀ (S T : Sheet G) (k : S.X → T.X)
    (hk : ∀ a : G, ∀ x, k (a • x) = a • k x) (x : S.X),
    app T (branch D (k x)) = descend B k hk (app S (branch D x))

def BranchMap.realizes (e : BranchMap D B) (a : G) : Prop :=
  ∀ (T : Sheet G) (x : T.X), e.app T (branch D x) = branch B (a • x)

theorem BranchMap.one_point (e : BranchMap D B) (T : Sheet G) (x : T.X) :
    ∃ a : G, e.app T (branch D x) = branch B (a • x) := by
  let S := T.orb x
  let o : S.X := ⟨x, MulAction.mem_orbit_self x⟩
  let k : S.X → T.X := fun y => y.val
  have hk : ∀ a : G, ∀ y, k (a • y) = a • k y := fun _ _ => rfl
  obtain ⟨y, hy⟩ := Quotient.exists_rep (e.app S (branch D o))
  obtain ⟨a, ha⟩ := MulAction.mem_orbit_iff.mp (show k y ∈ MulAction.orbit G x from y.property)
  refine ⟨a, ?_⟩
  have h := e.natural S T k hk o
  rw [← hy] at h
  exact h.trans (congrArg (branch B) ha.symm)

abbrev ProbePoint (G : Type) [Group G] [TopologicalSpace G] := Σ T : Sheet G, T.X

def projectsTo (p q : ProbePoint G) : Prop :=
  ∃ k : p.1.X → q.1.X, (∀ a : G, ∀ x, k (a • x) = a • k x) ∧ k p.2 = q.2

/-- A single product test dominates any finite list of pointed tests. -/
theorem common_probe (s : Finset (ProbePoint G)) :
    ∃ p : ProbePoint G, ∀ q ∈ s, projectsTo p q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let t : Level G := ⟨Unit, 1, fun b => by simp [Subsingleton.elim b ()]⟩
    exact ⟨⟨Sheet.regular t, (1 : t.Q)⟩, by simp⟩
  | @insert q s _ ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨⟨q.1.prod p.1, (q.2, p.2)⟩, ?_⟩
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | h
    · exact ⟨Prod.fst, fun _ _ => rfl, rfl⟩
    · obtain ⟨k,hk,ke⟩ := hp r h
      exact ⟨fun x => k x.2, fun a x => hk a x.2, ke⟩

theorem BranchMap.global_element [CompactSpace G] (e : BranchMap D B) :
    ∃ a : G, e.realizes a := by
  let C : ProbePoint G → Set G :=
    fun p => {a | e.app p.1 (branch D p.2) = branch B (a • p.2)}
  have cl (p : ProbePoint G) : IsClosed (C p) := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro a ha
    refine ⟨_, ?_, p.1.fibres p.2 (a • p.2), rfl⟩
    intro b hb h
    apply ha
    exact h.trans (congrArg (branch B) hb)
  have meet (s : Finset (ProbePoint G)) : (univ ∩ ⋂ i ∈ s, C i).Nonempty := by
    obtain ⟨p,hp⟩ := common_probe s
    obtain ⟨a,ha⟩ := e.one_point p.1 p.2
    refine ⟨a,trivial,mem_iInter.mpr fun i => mem_iInter.mpr fun hi => ?_⟩
    obtain ⟨k,hk,ke⟩ := hp i hi
    change e.app i.1 (branch D i.2) = branch B (a • i.2)
    rw [← ke, e.natural _ _ k hk, ha, ← hk]
    rfl
  obtain ⟨a,_,ha⟩ := isCompact_univ.inter_iInter_nonempty C cl meet
  exact ⟨a, fun T x => mem_iInter.mp ha ⟨T,x⟩⟩


/-- Equality in every finite orbit test detects a single left coset. -/
theorem same_branches (sep : Separates G) (hc : IsCompact (inertia B : Set G))
    (a b : G) :
    (∀ (T : Sheet G) (x : T.X), branch B (a • x) = branch B (b • x)) ↔
      a * b⁻¹ ∈ inertia B := by
  constructor
  · intro all
    by_contra bad
    obtain ⟨t,ht⟩ := separate_compact sep hc bad
    obtain ⟨u,hu,h⟩ := (branch_eq _ _).mp (all (Sheet.regular t) (1 : t.Q))
    change t.q u * (t.q b * 1) = t.q a * 1 at h
    simp only [mul_one] at h
    exact ht u hu (by rw [map_mul, map_inv, ← h, mul_inv_cancel_right])
  · intro h T x
    exact (branch_eq _ _).mpr ⟨_,h,by rw [← mul_smul, inv_mul_cancel_right]⟩

theorem BranchMap.same_map (sep : Separates G) (hc : IsCompact (inertia B : Set G))
    {e e' : BranchMap D B} {a b : G} (ha : e.realizes a) (hb : e'.realizes b) :
    e = e' ↔ a * b⁻¹ ∈ inertia B := by
  rw [← same_branches sep hc]
  constructor
  · rintro rfl T x
    rw [← ha T x, ← hb T x]
  · intro h
    have he : e.app = e'.app := by
      funext T z
      induction z using Quotient.ind with
      | _ x => exact (ha T x).trans ((h T x).trans (hb T x).symm)
    cases e
    cases e'
    congr

theorem BranchMap.carries (sep : Separates G) (hc : IsCompact (inertia B : Set G))
    {e : BranchMap D B} {a : G} (ha : e.realizes a) :
    ∀ u ∈ inertia D, a * u * a⁻¹ ∈ inertia B := by
  intro u hu
  apply (same_branches sep hc (a*u) a).mp
  intro T x
  rw [mul_smul, ← ha, ← ha]
  exact congrArg (e.app T) ((branch_eq _ _).mpr ⟨u,hu,rfl⟩)

/-- A transport exists already under subgroup inclusion. -/
def induceBranch (a : G) (incl : ∀ u ∈ inertia D, a*u*a⁻¹ ∈ inertia B) :
    BranchMap D B where
  app T := Quotient.map (fun x => a • x) fun x y h => by
    obtain ⟨u,hu,rfl⟩ := (branch_eq (D := D) x y).mp (Quotient.sound h)
    exact Quotient.exact ((branch_eq _ _).mpr
      ⟨_,incl u hu, by rw [← mul_smul, ← mul_smul, inv_mul_cancel_right]⟩)
  natural S T k hk x := congrArg (branch B) (hk a x).symm

theorem BranchMap.classify [CompactSpace G] (sep : Separates G)
    (hc : IsCompact (inertia B : Set G)) (e : BranchMap D B) :
    ∃ a : G, e.realizes a ∧ ∀ u ∈ inertia D, a*u*a⁻¹ ∈ inertia B := by
  obtain ⟨a,ha⟩ := e.global_element
  exact ⟨a,ha,BranchMap.carries sep hc ha⟩

variable {W : Type} [MulAction G W] (L : LocalData G W) {w v : W}

/-- Arithmetic witness over a common intermediate field. A root is
moved by local inertia at w and fixed by the local subgroup at v.
No coercion of an element outside the intermediate field group is used. -/
structure SplitWitness (w v : W) where
  N : Subgroup G
  roots : Type
  [act : MulAction N roots]
  root : roots
  ramified : ∃ u : N, (u : G) ∈ inertia (L.S w) ∧ u • root ≠ root
  split : ∀ u : N, (u : G) ∈ inertia (L.S v) → u • root = root

def HasSplitWitnesses : Prop := ∀ w v : W, w ≠ v → Nonempty (SplitWitness L w v)

theorem inertia_antichain (hs : HasSplitWitnesses L)
    (h : inertia (L.S w) ≤ inertia (L.S v)) : w = v := by
  by_contra ne
  obtain ⟨m⟩ := hs w v ne
  obtain ⟨u,hu,moved⟩ := m.ramified
  exact moved (m.split u (h hu))

theorem carries_place (hs : HasSplitWitnesses L) (a : G) :
    (∀ u ∈ inertia (L.S w), a*u*a⁻¹ ∈ inertia (L.S v)) ↔ a • w = v := by
  constructor
  · intro h
    apply inertia_antichain L hs
    intro u hu
    have back : a⁻¹*u*(a⁻¹)⁻¹ ∈ inertia (L.S w) := by
      change _ ∈ slice (L.S w) 0
      simpa only [inv_smul_smul] using
        L.equivariant (a • w) a⁻¹ 0 u (show u ∈ slice (L.S (a • w)) 0 from hu)
    simpa only [inv_inv, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right] using
      h _ back
  · rintro rfl u hu
    exact L.equivariant w a 0 u hu

def movePlace (a : G) (h : a • w = v) : BranchMap (L.S w) (L.S v) :=
  induceBranch a (by
    intro u hu
    rw [← h]
    exact L.equivariant w a 0 u hu)

theorem movePlace_realizes (a : G) (h : a • w = v) :
    (movePlace L a h).realizes a := fun _ _ => rfl



/-- A change of place automatically intertwines every integral return. -/
theorem transport_step {e : BranchMap (L.S w) (L.S v)} {a : G}
    (ha : e.realizes a) (place : a • w = v)
    (T : Sheet G) {j : ℤ} {f g : G} (hf : f ∈ slice (L.S w) j)
    (hg : g ∈ slice (L.S v) j) (z : Branch (L.S w) T.X) :
    e.app T (step hf z) = step hg (e.app T z) := by
  have moved : a*f*a⁻¹ ∈ slice (L.S v) j := by
    rw [← place]
    exact L.equivariant w a j f hf
  rw [step_independent hg moved]
  induction z using Quotient.ind with
  | _ x =>
    change e.app T (branch _ (f • x)) = step moved (e.app T (branch _ x))
    rw [ha, ha]
    change branch _ (a • f • x) = branch _ ((a*f*a⁻¹) • a • x)
    rw [← mul_smul, ← mul_smul, inv_mul_cancel_right]

theorem transport_bijective {e : BranchMap (L.S w) (L.S v)} {a : G}
    (ha : e.realizes a) (place : a • w = v) (T : Sheet G) :
    Function.Bijective (e.app T) := by
  have back : a⁻¹ • v = w := by rw [← place, inv_smul_smul]
  let b := movePlace L a⁻¹ back
  have hb : b.realizes a⁻¹ := movePlace_realizes L _ _
  have left : Function.LeftInverse (b.app T) (e.app T) := by
    intro z
    induction z using Quotient.ind with
    | _ x =>
      change b.app T (e.app T (branch _ x)) = branch _ x
      rw [ha, hb, inv_smul_smul]
  have right : Function.RightInverse (b.app T) (e.app T) := by
    intro z
    induction z using Quotient.ind with
    | _ x =>
      change e.app T (b.app T (branch _ x)) = branch _ x
      rw [hb, ha, smul_inv_smul]
  exact ⟨left.injective,right.surjective⟩

/-- No prior invertibility or compatibility with Frobenius is required. -/
theorem branch_rigidity [CompactSpace G] (sep : Separates G)
    (hc : IsCompact (inertia (L.S v) : Set G)) (hs : HasSplitWitnesses L)
    (e : BranchMap (L.S w) (L.S v)) :
    (∃ a : G, a • w = v ∧ e.realizes a) ∧
    (∀ T : Sheet G, Function.Bijective (e.app T)) ∧
    ∀ (T : Sheet G) {j : ℤ} {f g : G} (hf : f ∈ slice (L.S w) j)
      (hg : g ∈ slice (L.S v) j) (z : Branch (L.S w) T.X),
      e.app T (step hf z) = step hg (e.app T z) := by
  obtain ⟨a,ha,incl⟩ := e.classify sep hc
  have place := (carries_place L hs a).mp incl
  exact ⟨⟨a,place,ha⟩,transport_bijective L ha place,
    fun T _ _ _ hf hg z => transport_step L ha place T hf hg z⟩

/-- The full classification, including the identifications among representatives. -/
theorem branch_parametrization [CompactSpace G] (sep : Separates G)
    (hc : IsCompact (inertia (L.S v) : Set G)) (hs : HasSplitWitnesses L) :
    Function.Surjective (fun a : {g : G // g • w = v} => movePlace L a.val a.property) ∧
    ∀ (a b : {g : G // g • w = v}),
      movePlace L a.val a.property = movePlace L b.val b.property ↔
      a.val*b.val⁻¹ ∈ inertia (L.S v) := by
  constructor
  · intro e
    obtain ⟨a,place,ha⟩ := (branch_rigidity L sep hc hs e).1
    refine ⟨⟨a,place⟩, ?_⟩
    exact (BranchMap.same_map sep hc (movePlace_realizes L a place) ha).mpr
      (by rw [mul_inv_cancel]; exact Subgroup.one_mem _)
  · intro a b
    exact BranchMap.same_map sep hc (movePlace_realizes L a.val a.property)
      (movePlace_realizes L b.val b.property)

/-- Lifting a natural comparison to send an independently specified mark
to the same target is possible exactly when the original marks agree. -/
theorem independent_mark_test [CompactSpace G] (sep : Separates G)
    (hc : IsCompact (inertia (L.S v) : Set G)) (hs : HasSplitWitnesses L)
    (e : BranchMap (L.S w) (L.S v)) (u : W) :
    (∃ a : G, e.realizes a ∧ a • u = v) ↔ u = w := by
  constructor
  · rintro ⟨a,ha,hu⟩
    have hw := (carries_place L hs a).mp (BranchMap.carries sep hc ha)
    exact MulAction.injective a (hu.trans hw.symm)
  · rintro rfl
    obtain ⟨a,h,ha⟩ := (branch_rigidity L sep hc hs e).1
    exact ⟨a,ha,h⟩


/-- One finite sheet already witnesses the failure of factorization.
The two inputs are deliberately evaluated at the same sheets. -/
theorem finite_branch_witness (sep : Separates G)
    (hc : IsCompact (inertia (L.S w) : Set G)) (hs : HasSplitWitnesses L)
    {u : W} (ne : u ≠ w) :
    ∃ (T : Sheet G) (x y : T.X),
      branch (L.S u) x = branch (L.S u) y ∧ branch (L.S w) x ≠ branch (L.S w) y := by
  by_contra bad
  apply ne
  apply inertia_antichain L hs
  intro a ha
  have test (T : Sheet G) (x : T.X) :
      branch (L.S w) (a • x) = branch (L.S w) ((1 : G) • x) := by
    rw [one_smul]
    by_contra hn
    exact bad ⟨T,_,_,(branch_eq _ _).mpr ⟨a,ha,rfl⟩,hn⟩
  simpa only [inv_one, mul_one] using (same_branches sep hc a 1).mp test

/-- Even if the map on the second system can be chosen arbitrarily
and independently at each level, the square forces equality of marks. -/
theorem square_criterion [CompactSpace G] (sep : Separates G)
    (hw : IsCompact (inertia (L.S w) : Set G)) (hv : IsCompact (inertia (L.S v) : Set G))
    (hs : HasSplitWitnesses L) (e : BranchMap (L.S w) (L.S v)) (u : W) :
    (∀ T : Sheet G, ∃ k : Branch (L.S u) T.X → Branch (L.S v) T.X,
      ∀ x : T.X, k (branch (L.S u) x) = e.app T (branch (L.S w) x)) ↔ u = w := by
  constructor
  · intro factor
    by_contra ne
    obtain ⟨T,x,y,hxy,hne⟩ := finite_branch_witness L sep hw hs ne
    obtain ⟨k,hk⟩ := factor T
    apply hne
    apply ((branch_rigidity L sep hv hs e).2.1 T).injective
    rw [← hk, ← hk, hxy]
  · rintro rfl T
    exact ⟨e.app T, fun _ => rfl⟩

/-- Alternative proof using the first return instead of a ramification witness. -/
theorem forced_by_step (sep : Separates G)
    (hc : IsCompact (inertia (L.S v) : Set G))
    {a f g : G} {e : BranchMap (L.S w) (L.S v)} (ha : e.realizes a)
    (hf : f ∈ slice (L.S w) 1) (hg : g ∈ slice (L.S v) 1)
    (comm : ∀ (T : Sheet G) (z : Branch (L.S w) T.X),
      e.app T (step hf z) = step hg (e.app T z)) :
    a • w = v := by
  have h (T : Sheet G) (x : T.X) :
      branch (L.S v) ((a*f) • x) = branch (L.S v) ((g*a) • x) := by
    have eq := comm T (branch _ x)
    change e.app T (branch _ (f • x)) = step hg (e.app T (branch _ x)) at eq
    rw [ha,ha] at eq
    rw [mul_smul,mul_smul]
    exact eq
  have mem := (same_branches sep hc _ _).mp h
  have t := (first_translate hg 1 (a*f*a⁻¹)).mpr
    ⟨_,mem,by rw [zpow_one, mul_inv_rev]; group⟩
  exact unique_place L (j := 1) one_pos (L.equivariant w a 1 f hf) t

def Sheet.level (T : Sheet G) : Level G where
  Q := Equiv.Perm T.X
  q := MulAction.toPermHom G T.X
  fibre b := by
    have op := isOpen_iInter_of_finite (fun x => T.fibres x (b x))
    convert op using 1
    ext a
    rw [mem_iInter]
    exact Equiv.ext_iff

theorem common_observation (s : Finset (Sheet G)) :
    ∃ t : Level G, ∀ T ∈ s, ∀ a b, t.q a = t.q b → ∀ x : T.X, a • x = b • x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⟨Unit, 1, fun b => by simp [Subsingleton.elim b ()]⟩, by simp⟩
  | @insert T s _ ih =>
    obtain ⟨t,h⟩ := ih
    refine ⟨T.level.pair t, ?_⟩
    intro U hu a b eq
    rcases Finset.mem_insert.mp hu with rfl | hs
    · have e : U.level.q a = U.level.q b := congrArg Prod.fst eq
      exact fun x => DFunLike.congr_fun (show MulAction.toPermHom G U.X a =
        MulAction.toPermHom G U.X b from e) x
    · exact h U hs a b (congrArg Prod.snd eq)

/-- On any prescribed finite list the same integer exponent works everywhere. -/
theorem finite_power [CompactSpace G] (sep : Separates G)
    (hc : IsCompact (inertia (L.S w) : Set G)) (hs : HasSplitWitnesses L)
    (e : BranchMap (L.S w) (L.S w)) {f : G} (hf : f ∈ slice (L.S w) 1)
    (s : Finset (Sheet G)) :
    ∃ n : ℤ, ∀ T ∈ s, ∀ z : Branch (L.S w) T.X, e.app T z = step (first_zpow hf n) z := by
  obtain ⟨a,place,ha⟩ := (branch_rigidity L sep hc hs e).1
  obtain ⟨t,ht⟩ := common_observation s
  obtain ⟨n,u,hu,eq⟩ := L.residue t w f a hf place
  refine ⟨n,fun T hT z => ?_⟩
  induction z using Quotient.ind with
  | _ x =>
    change e.app T (branch _ x) = branch _ (f^n • x)
    rw [ha, ht T hT _ _ eq, mul_smul]
    exact branch_respects (first_zpow hf n) ((branch_eq _ _).mpr ⟨u,hu,rfl⟩)

/-- An equivariant deck transformation fixes a source branch but no target
branch. For distinct rational primes take a quadratic field ramified at
the first and split at the second, and use its nonidentity involution. -/
theorem no_branch_map (T : Sheet G) (k : T.X → T.X)
    (hk : ∀ a : G, ∀ x, k (a • x) = a • k x)
    (source : ∃ x : T.X, ∃ u ∈ inertia D, u • x = k x)
    (target : ∀ u ∈ inertia B, ∀ x : T.X, u • x = x)
    (free : ∀ x : T.X, k x ≠ x) : IsEmpty (BranchMap D B) := by
  constructor
  intro e
  obtain ⟨x,u,hu,hx⟩ := source
  have bx : branch D (k x) = branch D x := (branch_eq _ _).mpr ⟨u,hu,hx⟩
  have h := e.natural T T k hk x
  rw [bx] at h
  obtain ⟨y,hy⟩ := Quotient.exists_rep (e.app T (branch D x))
  rw [← hy] at h
  obtain ⟨v,hv,eq⟩ := (branch_eq (D := B) _ _).mp
    (show branch B (k y) = branch B y from h.symm)
  exact free y (eq.symm.trans (target v hv y))

end
end ReturnComparison
