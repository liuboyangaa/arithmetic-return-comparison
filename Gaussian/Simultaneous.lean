import Gaussian.Character

/-! Turn conjugators depending on a group element into one conjugator
for the whole map, using two independent algebraic numbers at each level.
The arguments use fixed elements only, not equality of complex characters
on all finite group representations. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory Set

def Moves (x : GalQ) (b : Qbar) (k : GalQ) := x (k b) ≠ k b

theorem transfer_moves {x y : GalQ} (h : Transfers x y) :
    ∃ a : GalQ, ∀ b k, Moves y b k → Moves x b (a⁻¹ * k) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, fun b k m e => m ?_⟩
  simpa [AlgEquiv.mul_apply] using ha _ e

theorem moves_conj (x u : GalQ) (b : Qbar) (k : GalQ) :
    Moves (u * x * u⁻¹) b k ↔ Moves x b (u⁻¹ * k) := by
  unfold Moves
  change u (x (u.symm (k b))) ≠ k b ↔ x (u.symm (k b)) ≠ u.symm (k b)
  exact not_congr u.toEquiv.eq_symm_apply.symm

theorem moves_mul {x y : GalQ} {b : Qbar} {k : GalQ} (h : ¬ Moves y b k) :
    Moves (x * y) b k ↔ Moves x b k := by
  have eq : y (k b) = k b := not_ne_iff.mp h
  unfold Moves
  rw [AlgEquiv.mul_apply, eq]

theorem mul_moves {x y : GalQ} {b : Qbar} {k : GalQ} (h : ¬ Moves x b k) :
    Moves (x * y) b k ↔ Moves y b k := by
  have eq : x (k b) = k b := not_ne_iff.mp h
  exact not_congr ⟨fun e => x.injective (e.trans eq.symm), fun e => (congrArg x e).trans eq⟩

/-- The first element moves the first number, and can move its conjugates
only at the identity label. It fixes all conjugates of the second number. -/
structure Detects (t : Level GalQ) (x : GalQ) (b c : Qbar) : Prop where
  here : x b ≠ b
  alone : ∀ k, Moves x b k → t.q k = 1
  other : ∀ k, ¬ Moves x c k

def TwoTests (t : Level GalQ) : Prop :=
  ∃ (x y : GalQ) (b c : Qbar), Detects t x b c ∧ Detects t y c b

variable {G : Type} [Group G] {γ δ : G →* GalQ}

theorem align_test {t : Level GalQ} {z : G} {b c : Qbar}
    (h : Transfers (γ z) (δ z)) (rev : Transfers (δ z) (γ z))
    (m : Detects t (γ z) b c) :
    (∃ k, Moves (δ z) b k) ∧ (∀ k, ¬ Moves (δ z) c k) := by
  obtain ⟨a, ha⟩ := transfer_moves h
  obtain ⟨d, hd⟩ := transfer_moves rev
  exact ⟨⟨_, hd b 1 m.here⟩, fun k l => m.other _ (ha c k l)⟩

theorem simultaneous_level (t : Level GalQ) (tests : TwoTests t)
    (sur : Function.Surjective γ) (fwd : ∀ z, Transfers (γ z) (δ z))
    (rev : ∀ z, Transfers (δ z) (γ z)) :
    ∃ a, ∀ z, t.q (δ z * a) = t.q (a * γ z) := by
  obtain ⟨x, y, b, c, hb, hc⟩ := tests
  obtain ⟨r, rfl⟩ := sur x
  obtain ⟨s, rfl⟩ := sur y
  obtain ⟨⟨k, mk⟩, nc⟩ := align_test (fwd r) (rev r) hb
  obtain ⟨⟨l, ml⟩, nb⟩ := align_test (fwd s) (rev s) hc
  have eq (u : G) : t.q (δ u * l) = t.q (k * γ u) := by
    have h := fwd (r * (u * s * u⁻¹))
    simp only [map_mul, map_inv] at h
    obtain ⟨a, move⟩ := transfer_moves h
    have p := move b k ((moves_mul (mt (moves_conj ..).mp (nb _))).mpr mk)
    have q := move c (δ u * l) ((mul_moves (nc _)).mpr
      ((moves_conj ..).mpr (by simpa using ml)))
    have e := hb.alone _ ((moves_mul (mt (moves_conj ..).mp (hc.other _))).mp p)
    have f := hc.alone _ ((moves_conj ..).mp ((mul_moves (hb.other _)).mp q))
    rw [map_mul, map_inv, inv_mul_eq_one] at e
    rw [map_mul, map_inv, inv_mul_eq_one, map_mul t.q a⁻¹, map_inv, eq_inv_mul_iff_mul_eq] at f
    rw [map_mul t.q k, ← e]
    exact f.symm
  have same : t.q l = t.q k := by simpa using eq 1
  exact ⟨k, fun u => by simpa only [map_mul, same] using eq u⟩

/-- Close the tower by a single compactness argument. -/
theorem simultaneous (tests : ∀ t, TwoTests t)
    (sur : Function.Surjective γ) (fwd : ∀ z, Transfers (γ z) (δ z))
    (rev : ∀ z, Transfers (δ z) (γ z)) :
    ∃ a, ∀ z, δ z * a = a * γ z := by
  let C (t : Level GalQ) := {a : GalQ | ∀ z, t.q (δ z * a) = t.q (a * γ z)}
  have cl (t) : IsClosed (C t) := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro a n
    obtain ⟨z, ne⟩ := not_forall.mp (show ¬∀ z, t.q (δ z * a) = t.q (a * γ z) from n)
    refine ⟨_, fun d e h => ne ?_, t.fibre (t.q a), rfl⟩
    simpa only [map_mul, show t.q d = t.q a from e] using h z
  have dir : Directed (· ≥ ·) C := by
    intro t u
    exact ⟨t.pair u, fun _ h z => congrArg Prod.fst (h z),
      fun _ h z => congrArg Prod.snd (h z)⟩
  let : Nonempty (Level GalQ) := ⟨⟨Unit, 1, fun b => by simp [Subsingleton.elim b ()]⟩⟩
  have fin (s : Finset (Level GalQ)) : (univ ∩ ⋂ i ∈ s, C i).Nonempty := by
    obtain ⟨t, le⟩ := dir.finset_le s
    obtain ⟨d, h⟩ := simultaneous_level t (tests t) sur fwd rev
    exact ⟨d, mem_univ _, mem_iInter.mpr fun i => mem_iInter.mpr fun hi => le i hi h⟩
  obtain ⟨a, _, all⟩ := isCompact_univ.inter_iInter_nonempty C cl fin
  refine ⟨a, fun z => by_contradiction fun ne => ?_⟩
  obtain ⟨t, ht⟩ := levels_separate _ _ ne
  exact ht ((mem_iInter.mp all t) z)

theorem simultaneous_unique (tests : ∀ t, TwoTests t)
    (sur : Function.Surjective γ) {a d : GalQ} (ha : ∀ z, δ z * a = a * γ z)
    (hd : ∀ z, δ z * d = d * γ z) : a = d := by
  by_contra ne
  obtain ⟨t, ht⟩ := levels_separate _ _ ne
  obtain ⟨x, _, b, _, h, _⟩ := tests t
  obtain ⟨z, rfl⟩ := sur x
  have comm : γ z * (a⁻¹ * d) = a⁻¹ * d * γ z := by
    apply mul_left_cancel (a := a)
    rw [← mul_assoc a (γ z), ← ha, mul_assoc (δ z), mul_inv_cancel_left,
      hd, ← mul_assoc a (a⁻¹ * d), mul_inv_cancel_left]
  have m : Moves (γ z) b (a⁻¹ * d) := by
    intro eq
    have p := DFunLike.congr_fun comm b
    exact h.here ((a⁻¹ * d).injective (p.symm.trans eq))
  exact ht (inv_mul_eq_one.mp (by rw [← map_inv, ← map_mul]; exact h.alone _ m))

end ReturnComparison.Gaussian
