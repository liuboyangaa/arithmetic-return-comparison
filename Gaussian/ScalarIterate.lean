import Gaussian.ScalarBound

/-! There is no need to suppose the intertwiner has height zero. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Lin.Sub
open ShtukaTheory ShtukaTheory.ModelOverPrimes
open Filter Scalars
open scoped Classical
namespace ScalarActions
variable {L : Lin} [World L] {A B : Zones L} {f g : L.Map Unit Unit}
    {U V W : L.Div} {x y : Qbar} {a b : ℕ → Qbar}

theorem sandwich {r s : L.Map Unit Unit} (m : r.Mor 0 (fun _ => V))
    (k : s.Mor 0 (fun _ => W)) (h : f.Mor 0 (fun _ => U)) :
    (r * f * s).Mor 0 (fun _ => U + (V + W)) := by
  have b : f.Mor (fun _ => W) (fun _ => U + W) := by simpa using h.add_const W
  have a : r.Mor (fun _ => U + W) (fun _ => U + (V + W)) := by
    rw [show U + (V + W) = V + (U + W) by abel]
    simpa using m.add_const (U + W)
  rw [mul_assoc]
  exact a.mul (b.mul k)

theorem iterate_bound {r s : L.Map Unit Unit} (m : r.Mor 0 (fun _ => V))
    (k : s.Mor 0 (fun _ => W)) (h : f.Mor 0 (fun _ => U))
    (e : r * f * s = f) (n : ℕ) :
    f.Mor 0 (fun _ => U + n • (V + W)) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [succ_nsmul,← add_assoc]
    simpa only [e] using sandwich m k ih

theorem meet_shift (U D : L.Div) (n : ℕ) :
    U ⊓ (U + n • D) = U - n • ((-D) ⊔ 0) := by
  ext i
  simp
  have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  rcases le_total 0 (D.val i) with h|h
  · simp [max_eq_right (neg_nonpos.mpr h), min_eq_left (le_add_of_nonneg_right
      (mul_nonneg this h))]
  · simp [max_eq_left (neg_nonneg.mpr h),min_eq_right
      (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos this h)),sub_eq_add_neg]

theorem unbounded_shift {r s : L.Map Unit Unit} (m : r.Mor 0 (fun _ => V))
    (k : s.Mor 0 (fun _ => W)) (h : f.Mor 0 (fun _ => U))
    (e : r * f * s = f) (u : f ≠ 0) :
    ddeg ((-(V+W)) ⊔ 0) = 0 := by
  refine le_antisymm ?_ (divisor_degree_nonneg le_sup_right)
  by_contra! pos
  obtain ⟨n,j⟩ := exists_nat_gt (ddeg U / ddeg ((-(V+W)) ⊔ 0))
  have b := meet_nonneg u h (iterate_bound m k h e n)
  rw [meet_shift,map_sub,map_nsmul,nsmul_eq_mul] at b
  exact ((div_lt_iff₀ pos).mp j).not_ge (sub_nonneg.mp b)

end ScalarActions
end ReturnComparison.Gaussian
