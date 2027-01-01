import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Polynomial Filter Topology

/-!
Two independent absolute values cannot both be preserved by a nonidentity
automorphism of an algebraic closure of the rationals. The proof uses only
products over finite orbits and an interpolation of monic polynomials.
-/
noncomputable section
namespace ReturnComparison
namespace TwoPlaces

variable {K : Type*} [Field K]

theorem root_near [IsAlgClosed K] (v : AbsoluteValue K ℝ)
    {P : K[X]} {d : ℕ} (hp : P.IsMonicOfDegree d)
    (x : K) {r : ℝ} (hr : 0 < r) (he : v (P.eval x) < r ^ d) :
    ∃ y ∈ P.roots, v (x - y) < r := by
  by_contra! h
  have hcard := (splits_iff_card_roots.mp (IsAlgClosed.splits P)).trans hp.natDegree_eq
  apply he.not_ge
  rw [(IsAlgClosed.splits P).eval_eq_prod_roots_of_monic hp.monic, map_multiset_prod,
    Multiset.map_map, ← hcard]
  simpa [Function.comp_def] using Multiset.prod_map_le_prod_map₀
    (s := P.roots) (fun _ => r) (fun y => v (x - y)) (fun _ _ => hr.le) h

variable [CharZero K]

theorem separated (v : AbsoluteValue K ℝ) (d : ℕ) :
    ∃ r > (0 : ℝ), ∀ i j : Fin d, ∀ z : K, v ((i.val : K) - z) < r →
      v ((j.val : K) - z) < r → i = j := by
  have e : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i j : Fin d, i ≠ j →
      r + r < v ((i.val : K) - (j.val : K)) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact .of_forall fun _ hn => (hn hij).elim
    have h : 0 < v ((i.val : K) - (j.val : K)) :=
      v.pos (sub_ne_zero.mpr fun he => hij (Fin.ext (Nat.cast_injective he)))
    have ht : Tendsto (fun r : ℝ => r + r) (𝓝[>] 0) (𝓝 (0 + 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.add tendsto_id)
    exact (ht.eventually (gt_mem_nhds (by simpa using h))).mono fun _ hh _ => hh
  obtain ⟨r, hr, hh⟩ := (Filter.Eventually.and (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin) e).exists
  refine ⟨r, hr, fun i j z hi hj => by_contra fun ne => (hh i j ne).not_ge ?_⟩
  have a := v.add_le ((i.val : K) - z) (z - j.val)
  rw [sub_add_sub_cancel, v.map_sub z] at a
  exact a.trans (add_le_add hi.le hj.le)

theorem all_roots_fixed [IsAlgClosed K] (v : AbsoluteValue K ℝ)
    (g : K ≃ₐ[ℚ] K) (iso : ∀ x, v (g x) = v x)
    {P : K[X]} {d : ℕ} (hp : P.IsMonicOfDegree d)
    (inv : ∀ x, P.eval (g x) = g (P.eval x))
    {r : ℝ} (hr : 0 < r)
    (sep : ∀ i j : Fin d, ∀ z : K, v ((i.val : K) - z) < r →
      v ((j.val : K) - z) < r → i = j)
    (near : ∀ i : Fin d, v (P.eval i.val) < r ^ d) :
    ∀ y ∈ P.roots, g y = y := by
  classical
  choose z hz sz using fun i => root_near v hp _ hr (near i)
  have inj : Function.Injective z := fun i j e =>
    sep i j (z j) (e ▸ sz i) (sz j)
  have eq : Finset.univ.image z = P.roots.toFinset := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun i _ =>
      Multiset.mem_toFinset.mpr (hz i)) ?_
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
    exact P.roots.toFinset_card_le.trans ((Polynomial.card_roots' P).trans_eq hp.natDegree_eq)
  have cover {y} (hy : y ∈ P.roots) : ∃ i, z i = y := by
    have hm := Multiset.mem_toFinset.mpr hy
    rw [← eq] at hm
    exact (Finset.mem_image.mp hm).imp fun _ h => h.2
  intro y hy
  have hgy : g y ∈ P.roots := by
    rw [mem_roots hp.ne_zero, IsRoot.def, inv, (mem_roots hp.ne_zero).mp hy, map_zero]
  obtain ⟨i, rfl⟩ := cover hy
  obtain ⟨j, hj⟩ := cover hgy
  have h : v ((i.val : K) - g (z i)) < r := by
    simpa only [map_sub, map_natCast] using (iso ((i.val : K) - z i)).trans_lt (sz i)
  have ij := sep i j (g (z i)) h (hj ▸ sz j)
  exact hj.symm.trans (congrArg z ij.symm)

theorem fixed_separator [Algebra.IsAlgebraic ℚ K] (g : K ≃ₐ[ℚ] K)
    {v w : AbsoluteValue K ℝ} (hv : v.IsNontrivial) (hw : w.IsNontrivial)
    (hne : ¬ v.IsEquiv w) (iv : ∀ x, v (g x) = v x) (iw : ∀ x, w (g x) = w x) :
    ∃ b : K, g b = b ∧ 1 < v b ∧ w b < 1 := by
  classical
  obtain ⟨a, ha, hb⟩ := AbsoluteValue.exists_one_lt_lt_one_of_not_isEquiv hv hw hne
  let s : Set K := Set.range fun n : ℕ => (g ^ n) a
  have fin : s.Finite := by
    refine ((minpoly ℚ a).aroots K).toFinset.finite_toSet.subset ?_
    rintro _ ⟨n, rfl⟩
    apply Multiset.mem_toFinset.mpr
    refine mem_aroots.mpr ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral a), ?_⟩
    rw [← minpoly.algEquiv_eq (g ^ n) a, minpoly.aeval]
  let S := fin.toFinset
  have act : S.image g = S := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun x hx => ?_)
      (Finset.card_image_of_injective _ g.injective).ge
    obtain ⟨i, rfl⟩ := fin.mem_toFinset.mp hx
    exact fin.mem_toFinset.mpr ⟨i+1, by simp only [pow_succ', AlgEquiv.mul_apply]⟩
  have pos : 0 < S.card := Finset.card_pos.mpr ⟨a, fin.mem_toFinset.mpr ⟨0, rfl⟩⟩
  have norm (u : AbsoluteValue K ℝ) (iu : ∀ x, u (g x) = u x) :
      u (∏ x ∈ S, x) = u a ^ S.card := by
    rw [map_prod]
    conv_rhs => rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun x hx => ?_
    obtain ⟨i, rfl⟩ := fin.mem_toFinset.mp hx
    clear hx
    induction i with
    | zero => rfl
    | succ i ih =>
      simp only [pow_succ', AlgEquiv.mul_apply, iu]
      exact ih
  refine ⟨∏ x ∈ S, x, ?_, ?_, ?_⟩
  · rw [map_prod]
    have := Finset.prod_image (f := fun x => x) (s := S) g.injective.injOn
    rw [act] at this
    exact this.symm
  · rw [norm v iv]
    exact one_lt_pow₀ ha pos.ne'
  · rw [norm w iw]
    exact pow_lt_one₀ (w.nonneg _) hb pos.ne'

theorem fixed_parameters [Algebra.IsAlgebraic ℚ K] (g : K ≃ₐ[ℚ] K)
    {v w : AbsoluteValue K ℝ} (hv : v.IsNontrivial) (hw : w.IsNontrivial)
    (hne : ¬ v.IsEquiv w) (iv : ∀ x, v (g x) = v x) (iw : ∀ x, w (g x) = w x) :
    ∃ t : ℕ → K, (∀ n, g (t n) = t n) ∧
      Tendsto (fun n => v (t n)) atTop (𝓝 0) ∧
      Tendsto (fun n => w (1 - t n)) atTop (𝓝 0) := by
  obtain ⟨b, fix, big, small⟩ := fixed_separator g hv hw hne iv iw
  refine ⟨fun n => 1 / (1 + b ^ n), fun n => by simp [fix],
    AbsoluteValue.tendsto_div_one_add_pow_nhds_zero big, ?_⟩
  have h := (tendsto_const_nhds (x := (1 : WithAbs w))).sub
    (WithAbs.tendsto_one_div_one_add_pow_nhds_one small)
  rw [sub_self] at h
  have e := tendsto_zero_iff_norm_tendsto_zero.mp h
  simp_rw [← WithAbs.norm_toAbs_eq]
  exact e

theorem perturb [IsAlgClosed K] (v w : AbsoluteValue K ℝ)
    (g : K ≃ₐ[ℚ] K) (iw : ∀ x, w (g x) = w x) {P : K[X]} {d : ℕ}
    (hd : d ≠ 0) (hP : P.IsMonicOfDegree d) (cg : ∀ y, P.eval (g y) = g (P.eval y))
    (x : K) (hx : P.eval x = 0) (t : ℕ → K) (fix : ∀ n, g (t n) = t n)
    (ht : Tendsto (fun n => v (t n)) atTop (𝓝 0))
    (ht' : Tendsto (fun n => w (1 - t n)) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) : ∃ z, g z = z ∧ v (x - z) < ε := by
  let Q : K[X] := ∏ i : Fin d, (X - C (i.val : K))
  have mq : Q.IsMonicOfDegree d := by
    refine ⟨?_, monic_prod_X_sub_C (fun i : Fin d => (i.val : K)) Finset.univ⟩
    unfold Q
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have qzero (i : Fin d) : Q.eval (i.val : K) = 0 := by
    unfold Q
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have qfix (y : K) : Q.eval (g y) = g (Q.eval y) := by
    simp [Q, eval_prod, map_prod]
  let R (n : ℕ) := P + C (t n) * (Q - P)
  have mr (n) : (R n).IsMonicOfDegree d :=
    hP.add_right ((natDegree_C_mul_le _ _).trans_lt (mq.natDegree_sub_lt hd hP))
  have rinv (n : ℕ) (y : K) : (R n).eval (g y) = g ((R n).eval y) := by
    simp only [R, eval_add, eval_mul, eval_C, eval_sub, cg, qfix, map_add, map_mul, map_sub, fix]
  obtain ⟨r, hr, sep⟩ := separated w d
  have close : ∀ᶠ n in atTop, ∀ i : Fin d, w ((R n).eval (i.val : K)) < r ^ d := by
    refine eventually_all.mpr fun i => ?_
    have e (n) : (R n).eval (i.val : K) = (1 - t n) * P.eval (i.val : K) := by
      simp only [R, eval_add, eval_mul, eval_C, eval_sub, qzero]
      ring
    simp_rw [e, map_mul]
    exact (ht'.mul_const (w (P.eval (i.val : K)))).eventually
      (gt_mem_nhds (by rw [zero_mul]; exact pow_pos hr _))
  have near : ∀ᶠ n in atTop, v ((R n).eval x) < ε ^ d := by
    simp only [R, eval_add, eval_mul, eval_C, eval_sub, hx, sub_zero, zero_add, map_mul]
    exact (ht.mul_const (v (Q.eval x))).eventually
      (gt_mem_nhds (by rw [zero_mul]; exact pow_pos he _))
  obtain ⟨n, a, b⟩ := (close.and near).exists
  obtain ⟨z, hz, l⟩ := root_near v (mr n) x he b
  exact ⟨z, all_roots_fixed w g iw (mr n) (rinv n) hr sep a z hz, l⟩

/-- A two-place rigidity theorem. No prescribed action on either residue
field is needed. In particular this also applies to inertia elements. -/
theorem disjoint [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K] (g : K ≃ₐ[ℚ] K)
    {v w : AbsoluteValue K ℝ} (hv : v.IsNontrivial) (hw : w.IsNontrivial)
    (hne : ¬ v.IsEquiv w) (iv : ∀ x, v (g x) = v x) (iw : ∀ x, w (g x) = w x) :
    g = 1 := by
  obtain ⟨t, fix, ht, ht'⟩ := fixed_parameters g hv hw hne iv iw
  ext x
  change g x = x
  by_contra ne
  have pos := v.pos (sub_ne_zero.mpr ne)
  let P := (minpoly ℚ x).map (algebraMap ℚ K)
  have hx : P.eval x = 0 := by unfold P; rw [eval_map_algebraMap, minpoly.aeval]
  have cg (y) : P.eval (g y) = g (P.eval y) := by
    unfold P
    rw [eval_map_algebraMap, eval_map_algebraMap]
    exact aeval_algHom_apply g.toAlgHom y _
  have mon : P.Monic := (minpoly.monic (Algebra.IsIntegral.isIntegral x)).map _
  have hd : P.natDegree ≠ 0 := by
    intro h
    have hdeg : P.IsMonicOfDegree 0 := ⟨h, mon⟩
    rw [isMonicOfDegree_zero_iff.mp hdeg, eval_one] at hx
    exact one_ne_zero hx
  obtain ⟨z, hz, h⟩ := perturb v w g iw hd ⟨rfl, mon⟩ cg x hx t fix ht ht'
    (half_pos pos)
  have hy : v (g x - z) = v (x - z) := by simpa [hz] using iv (x - z)
  have l := v.add_le (g x - z) (z - x)
  rw [sub_add_sub_cancel, hy, v.map_sub z] at l
  linarith


/-- Common normalization eliminates powers of an equivalent absolute value. -/
theorem normalized [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K] {g : K ≃ₐ[ℚ] K}
    (ng : g ≠ 1) {v w : AbsoluteValue K ℝ} {a : K} (ha : a ≠ 0)
    (hn : v a ≠ 1) (h : v a = w a)
    (iv : ∀ x, v (g x) = v x) (iw : ∀ x, w (g x) = w x) :
    v = w := by
  have he : v.IsEquiv w := by
    by_contra ne
    exact ng (disjoint g ⟨a, ha, hn⟩ ⟨a, ha, h ▸ hn⟩ ne iv iw)
  obtain ⟨c, _, eq⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp he
  have hc : v a ^ c = v a := (congrFun eq a).trans h.symm
  have logne : Real.log (v a) ≠ 0 := (Real.log_ne_zero_of_pos_of_ne_one (v.pos ha) hn)
  have ec : c = 1 := by
    have t := congrArg Real.log hc
    rw [Real.log_rpow (v.pos ha)] at t
    exact mul_right_cancel₀ logne (t.trans (one_mul _).symm)
  subst c
  exact AbsoluteValue.ext fun x => (Real.rpow_one (v x)).symm.trans (congrFun eq x)

end TwoPlaces
end ReturnComparison
