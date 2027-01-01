import Windows

/-! Recovering a finite slope measure, and the sharp loss at nonnegative widths. -/
set_option autoImplicit false
namespace ReturnComparison
open Finset
noncomputable section

def cap (S : Finset ℝ) (m : ℝ → ℝ) (w : ℝ) : ℝ :=
  ∑ s ∈ S, m s * max (w+s) 0

def defect (h : ℝ → ℝ) (w e : ℝ) := h (w+e) + h (w-e) - 2*h w

theorem isolate (S : Finset ℝ) (s : ℝ) (d : ℝ) (hd : 0 < d) :
    ∃ e : ℝ, 0 < e ∧ e ≤ d ∧ ∀ t ∈ S, t ≠ s → e ≤ |t-s| := by
  classical
  let U := S.erase s
  by_cases h : U.Nonempty
  · obtain ⟨u,hu,lo⟩ := U.exists_min_image (fun t => |t-s|) h
    exact ⟨min d |u-s|, lt_min hd (abs_pos.mpr (sub_ne_zero.mpr (mem_erase.mp hu).1)),
      min_le_left _ _, fun t ht ne => (min_le_right _ _).trans (lo t (mem_erase.mpr ⟨ne,ht⟩))⟩
  · exact ⟨d,hd,le_rfl,fun t ht ne => (h ⟨t,mem_erase.mpr ⟨ne,ht⟩⟩).elim⟩

theorem atomic_defect (S : Finset ℝ) (m : ℝ → ℝ) {s e : ℝ} (hs : s ∈ S)
    (he : 0 < e) (gap : ∀ t ∈ S, t ≠ s → e ≤ |t-s|) :
    defect (cap S m) (-s) e = m s * e := by
  unfold defect cap
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single_of_mem s hs]
  · rw [show -s+e+s=e by ring, show -s-e+s= -e by ring, neg_add_cancel,
      max_eq_left he.le, max_eq_right (neg_nonpos.mpr he.le), max_self]
    ring
  · intro t ht ne
    have b := gap t ht ne
    rcases le_total t s with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at b
      rw [max_eq_right (show -s+e+t ≤ 0 by linarith),
          max_eq_right (show -s-e+t ≤ 0 by linarith),
          max_eq_right (show -s+t ≤ 0 by linarith)]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at b
      rw [max_eq_left (show 0 ≤ -s+e+t by linarith),
          max_eq_left (show 0 ≤ -s-e+t by linarith),
          max_eq_left (show 0 ≤ -s+t by linarith)]
      ring

theorem local_mass (S : Finset ℝ) (m n : ℝ → ℝ) {s d : ℝ} (hs : s ∈ S) (hd : 0 < d)
    (eq : ∀ w, -s-d ≤ w → w ≤ -s+d → cap S m w = cap S n w) : m s = n s := by
  obtain ⟨e,he,le,gap⟩ := isolate S s d hd
  have h : defect (cap S m) (-s) e = defect (cap S n) (-s) e := by
    unfold defect
    rw [eq (-s+e) (by linarith) (by linarith), eq (-s-e) (by linarith) (by linarith),
        eq (-s) (by linarith) (by linarith)]
  rw [atomic_defect S m hs he gap, atomic_defect S n hs he gap] at h
  exact mul_right_cancel₀ he.ne' h

theorem all_widths (S : Finset ℝ) (m n : ℝ → ℝ) :
    cap S m = cap S n ↔ ∀ s ∈ S, m s = n s := by
  constructor
  · intro eq s hs
    exact local_mass S m n hs zero_lt_one fun w _ _ => congrFun eq w
  · intro eq
    funext w
    exact sum_congr rfl fun t ht => by rw [eq t ht]

def linearPart (S : Finset ℝ) (m : ℝ → ℝ) (w : ℝ) : ℝ :=
  ∑ s ∈ S, m s * (w+s)

theorem linear_formula (S : Finset ℝ) (m : ℝ → ℝ) (w : ℝ) :
    linearPart S m w = (∑ s ∈ S, m s)*w + ∑ s ∈ S, m s*s := by
  simp only [linearPart, mul_add, sum_add_distrib, sum_mul]

theorem eventually_linear (S : Finset ℝ) (m : ℝ → ℝ) (w : ℝ)
    (h : ∀ s ∈ S, 0 ≤ w+s) : cap S m w = linearPart S m w :=
  sum_congr rfl fun s hs => by rw [max_eq_left (h s hs)]

theorem nonnegative_widths (S : Finset ℝ) (m n : ℝ → ℝ) :
    (∀ w, 0 ≤ w → cap S m w = cap S n w) ↔
      (∀ s ∈ S, s < 0 → m s = n s) ∧
      (∑ s ∈ S, m s) = (∑ s ∈ S, n s) ∧
      (∑ s ∈ S, m s*s) = (∑ s ∈ S, n s*s) := by
  constructor
  · intro e
    refine ⟨fun s hs h => local_mass S m n hs (neg_pos.mpr h) (fun w lo _ =>
      e w (by linarith)), ?_⟩
    let W := ∑ s ∈ S, |s|
    have hw : 0 ≤ W := sum_nonneg fun _ _ => abs_nonneg _
    have eq (w : ℝ) (h : W ≤ w) : linearPart S m w = linearPart S n w := by
      have b (s) (hs : s ∈ S) : 0 ≤ w+s := by
        have l : |s| ≤ W := single_le_sum (f := fun t => |t|) (fun _ _ => abs_nonneg _) hs
        linarith [neg_le_abs s]
      rw [← eventually_linear S m w b, ← eventually_linear S n w b, e w (hw.trans h)]
    have a := eq W le_rfl
    have b := eq (W+1) (by linarith)
    simp only [linear_formula] at a b
    have rank : (∑ s ∈ S, m s) = (∑ s ∈ S, n s) := by linarith
    rw [rank] at a
    exact ⟨rank, add_left_cancel a⟩
  · rintro ⟨neg,r,d⟩ w hw
    have diff : cap S m w - linearPart S m w = cap S n w - linearPart S n w := by
      simp only [cap, linearPart, ← sum_sub_distrib]
      apply sum_congr rfl
      intro s hs
      rcases lt_or_ge s 0 with h | h
      · rw [neg s hs h]
      · rw [max_eq_left (add_nonneg hw h), sub_self, sub_self]
    rw [linear_formula, linear_formula, r, d] at diff
    exact sub_left_injective diff

/-- Same rank, degree and all nonnegative section ranks. A negative test separates. -/
theorem missing_negative :
    (∀ w : ℝ, 0 ≤ w → max (w+1) 0 + max (w+3) 0 = 2 * max (w+2) 0) ∧
    max ((-2:ℝ)+1) 0 + max ((-2:ℝ)+3) 0 ≠ 2 * max ((-2:ℝ)+2) 0 := by
  constructor
  · intro w h
    rw [max_eq_left (show 0 ≤ w+1 by linarith), max_eq_left (show 0 ≤ w+3 by linarith),
        max_eq_left (show 0 ≤ w+2 by linarith)]
    ring
  · norm_num

end
end ReturnComparison
