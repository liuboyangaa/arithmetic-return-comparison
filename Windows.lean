import Comparison

/-! Numerical consequences for bundles, sections and intersections.
The hypotheses specify exactly which operations are being compared. -/

set_option autoImplicit false
namespace ReturnComparison
open Set
noncomputable section

section Numerical
variable {X : Type} [PartialOrder X] {r h : X → ℝ}

def scores (r h : X → ℝ) (a b : X) : Set (ℝ × ℝ) :=
  (fun z => (r z - r a, h a - h z)) '' Icc a b

def supportValue (S : Set (ℝ × ℝ)) (w : ℝ) : ℝ :=
  sSup ((fun v => v.2 + w * v.1) '' S)

theorem interval_formula (r h : X → ℝ) (a b : X) (w : ℝ) :
    sSup ((fun z => h a - h z + w * (r z - r a)) '' Icc a b) =
    supportValue (scores r h a b) w := by
  rw [scores, supportValue, image_image]

/-- A neutral interval with no positive degree subobject. -/
theorem neutral_capacity (S : Set (ℝ × ℝ)) (R : ℝ)
    (lo : (0,0) ∈ S) (hi : (R,0) ∈ S)
    (bounds : ∀ v ∈ S, 0 ≤ v.1 ∧ v.1 ≤ R ∧ v.2 ≤ 0) (w : ℝ) :
    supportValue S w = R * max w 0 := by
  apply IsGreatest.csSup_eq
  constructor
  · rcases le_total w 0 with hw | hw
    · exact ⟨(0,0),lo,by simp [max_eq_right hw]⟩
    · exact ⟨(R,0),hi,by simp [max_eq_left hw,mul_comm]⟩
  · rintro _ ⟨v,hv,rfl⟩
    obtain ⟨l,u,b⟩ := bounds v hv
    rw [mul_comm R]
    exact (add_le_of_nonpos_left b).trans
      (mul_le_mul (le_max_left _ _) u l (le_max_right _ _))

/-- Saturation and the height law at zero divisor suffice for the sign. -/
theorem raw_nonnegative (h : X → ℝ) (s : X → X)
    (le : ∀ x, x ≤ s x) (sat : ∀ x, 0 ≤ h (s x))
    (strict : ∀ x, x < s x → h (s x) < h x) (x : X) : 0 ≤ h x := by
  rcases (le x).eq_or_lt with e | t
  · exact (sat x).trans (congrArg h e).ge
  · exact (sat x).trans (strict x t).le

omit [PartialOrder X] in
theorem positive_twist_obstruction {Y : Type} (h : X → ℝ) (d : Y → ℝ)
    (nn : ∀ x, 0 ≤ h x) (pos : ∃ y, 0 < d y) :
    ¬ ∀ y, ∃ x, d y = -h x := by
  rintro all
  obtain ⟨y,hy⟩ := pos
  obtain ⟨x,e⟩ := all y
  exact hy.not_ge (e.le.trans (neg_nonpos.mpr (nn x)))

/-- A numerical obstruction even allowing arbitrary choices of comparison
on objects and on products, provided the indicated ranks are preserved. -/
theorem raw_tensor_obstruction {R : ℝ} (left : R = 0 ∨ R = 1/2) :
    ¬ ∃ a b : ℝ, a = 1/2 ∧ b = R ∧ b = a*a := by
  rintro ⟨a,b,rfl,rfl,e⟩
  rcases left with h | h <;> norm_num [h] at e

/-- The singleton-coordinate fragment of the raw product. All sheaves
are reindexed back to the one-coordinate type before taking ranks.
No rank of a product is assumed, even in the separated case. -/
theorem raw_tensor_no_map {F X Y : Type} [Bot F] [SemilatticeInf X]
    (sat : F → X) (r : X → ℝ) (bot : r (sat ⊥) = 0) (apart : F → F → Prop)
    (prod : F → F → F) (off : ∀ x y, ¬ apart x y → prod x y = ⊥)
    (on : ∀ x y, apart x y → sat (prod x y) = sat x ⊓ sat y)
    (cut : ∃ x, r (sat x) = 1/2)
    (tensor : Y → Y → Y) (rank : Y → ℝ) (mul : ∀ x y, rank (tensor x y) = rank x * rank y) :
    ¬ ∃ f : F → Y, (∀ x, rank (f x) = r (sat x)) ∧
      (∀ x y, rank (f (prod x y)) = rank (tensor (f x) (f y))) := by
  obtain ⟨x,hx⟩ := cut
  have h : r (sat (prod x x)) = 0 ∨ r (sat (prod x x)) = 1/2 := by
    by_cases e : apart x x
    · right
      rw [on x x e, inf_idem, hx]
    · left
      rw [off x x e, bot]
  rintro ⟨f,rf,pf⟩
  exact raw_tensor_obstruction h ⟨_,_,(rf x).trans hx,rf (prod x x),
    (pf x x).trans (mul _ _)⟩

/-- A genuine product law on the independent locus, in degree = -height. -/
theorem independent_product (a b h k R H : ℝ) (rank : R = a*b)
    (height : H = b*h + a*k) : (R,-H) = (a*b,a*(-k)+(-h)*b) := by
  rw [rank, height]
  congr 1
  ring

end Numerical

section Masks

/-- Width may be restricted to a cofinal family, such as natural widths.
The target lattice is allowed to depend on width. -/
structure Windows (P : Type) [SemilatticeSup P] (cost : P → ℝ) where
  X : ℕ → Type
  [order : ∀ k, SemilatticeInf (X k)]
  mask : ∀ k, P → X k
  rank : ∀ k, X k → ℝ
  meet : ∀ k p q, mask k (p ⊔ q) = mask k p ⊓ mask k q
  window : ∀ k p, rank k (mask k p) = max ((k:ℝ) - cost p) 0

attribute [instance] Windows.order

variable {P : Type} [SemilatticeSup P] {cost : P → ℝ} (A B : Windows P cost)

theorem joint_rank (k : ℕ) (p q : P) :
    A.rank k (A.mask k p ⊓ A.mask k q) = B.rank k (B.mask k p ⊓ B.mask k q) := by
  rw [← A.meet, ← B.meet, A.window, B.window]

theorem order_recovery (strict : StrictMono cost) (p q : P) :
    p ≤ q ↔ ∀ k, A.mask k q ≤ A.mask k p := by
  constructor
  · intro le k
    have e := A.meet k p q
    rw [sup_eq_right.mpr le] at e
    exact e.le.trans inf_le_left
  · intro h
    by_contra hn
    have lt := strict (lt_of_le_of_ne (le_sup_right (a := p) (b := q))
      (fun e => hn (le_sup_left.trans e.ge)))
    obtain ⟨k,hk⟩ := exists_nat_gt (cost (p ⊔ q))
    have e := A.meet k p q
    rw [inf_eq_right.mpr (h k)] at e
    have r := congrArg (A.rank k) e
    rw [A.window, A.window, max_eq_left (sub_nonneg.mpr hk.le),
        max_eq_left (sub_nonneg.mpr (lt.trans hk).le)] at r
    exact lt.ne (sub_right_injective r).symm

theorem recover_cost (p q : P)
    (h : ∀ k, A.rank k (A.mask k p) = B.rank k (B.mask k q)) : cost p = cost q := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max (cost p) (cost q))
  have e := h k
  rw [A.window, B.window, max_eq_left (sub_nonneg.mpr ((le_max_left _ _).trans hk.le)),
    max_eq_left (sub_nonneg.mpr ((le_max_right _ _).trans hk.le))] at e
  exact sub_right_injective e

theorem wide_distance (k : ℕ) (p q : P) (h : cost (p ⊔ q) ≤ k) (mono : Monotone cost) :
    A.rank k (A.mask k p) + A.rank k (A.mask k q) -
      2 * A.rank k (A.mask k p ⊓ A.mask k q) =
    2 * cost (p ⊔ q) - cost p - cost q := by
  rw [← A.meet, A.window, A.window, A.window,
    max_eq_left (sub_nonneg.mpr ((mono le_sup_left).trans h)),
    max_eq_left (sub_nonneg.mpr ((mono le_sup_right).trans h)),
    max_eq_left (sub_nonneg.mpr h)]
  ring

open scoped NNReal
variable {ι : Type} [Fintype ι]

def mass (p : ι → ℝ≥0) : ℝ := ∑ i, (p i : ℝ)

theorem mass_strict : StrictMono (mass (ι := ι)) := by
  intro p q lt
  obtain ⟨i,hi⟩ := Function.ne_iff.mp lt.ne
  exact Finset.sum_lt_sum (fun j _ => NNReal.coe_le_coe.mpr (lt.le j))
    ⟨i,Finset.mem_univ _,NNReal.coe_lt_coe.mpr (lt_of_le_of_ne (lt.le i) hi)⟩

theorem mass_l1 (p q : ι → ℝ≥0) :
    2 * mass (p ⊔ q) - mass p - mass q = ∑ i, |(p i : ℝ) - q i| := by
  unfold mass
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change 2 * ((p i ⊔ q i : ℝ≥0) : ℝ) - p i - q i = _
  rcases le_total (p i) (q i) with e | e
  · rw [sup_eq_right.mpr e, abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr e))]
    ring
  · rw [sup_eq_left.mpr e, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr e))]
    ring

end Masks
end
end ReturnComparison
