import Gaussian.Relabel

/-! The weak Frobenius condition in Tied is genuinely weaker than
exact stability of its given zones. The counterexample is at the level
of Tied. No ultramatrix structure is claimed on the changed zones. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory ShtukaTheory.ModelOverPrimes MeasureTheory
open GaussianFoundations
open GaussianFoundations.Integers (placesOver)

/-- Every finite place has another prolongation, including at 2.
Use the conjugates with sum 1 and product p. -/
theorem another_place (v : AlgebraicPrime) (hp : v.p.Prime) :
    ∃ w : AlgebraicPrime, w.p = v.p ∧ w ≠ v := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (1 - 4 * (v.p : Qbar)) (by decide : 0 < 2)
  let x := (1 + y) / 2
  have prod : x * (1 - x) = (v.p : Qbar) := by unfold x; linear_combination -hy / 4
  have ex : ∃ g : GalQ, g x ≠ x := by
    by_contra! all
    obtain ⟨r, he⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr all
    rw [← he] at prod
    have e : r * (1 - r) = (v.p : ℚ) := by
      apply (algebraMap ℚ Qbar).injective
      rwa [map_mul, map_sub, map_one, map_natCast]
    have h : (2 : ℚ) ≤ v.p := by exact_mod_cast hp.two_le
    nlinarith [sq_nonneg (2 * r - 1)]
  obtain ⟨g, hg⟩ := ex
  have other : g x = 1 - x := by
    have eq := congrArg g prod
    rw [map_mul, map_sub, map_one, map_natCast] at eq
    have z : (g x - x) * (g x - (1 - x)) = 0 := by linear_combination prod - eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr hg))
  refine ⟨g • v, rfl, fun e => ?_⟩
  have ord := fixed_abs e x
  rw [other] at ord
  have small := finite_lt_one hp
  rw [← prod, v.abs.map_mul, ord] at small
  have lt : v.abs x < 1 := by nlinarith [v.abs.nonneg x]
  have bound := (AlgebraicPrime.isNonarchimedean hp x (1-x)).trans_lt
    (max_lt lt (ord ▸ lt))
  simp at bound

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow}
  {A : Zones L} {c : GaussianFoundations.Curve L Z} {γ δ : Z →ₜ* GalQ}
  {p : Nat.Primes}

theorem no_fixed_marks (A : Zones L) (p : Nat.Primes) {g : GalQ} (ng : g ≠ 1) :
    ¬ ∀ᵐ x ∂placesOver A.primes p, g • mark A p x = mark A p x := by
  intro ae
  have all (v : AlgebraicPrime) (ev : v.p = p) : g • v = v := by
    refine AlgebraicPrime.ext (show (g • v).p = v.p from rfl) ?_
    refine AbsoluteValue.ext fun t => ?_
    have loc : AlgebraicPrime.LocConst
        (fun u : AlgebraicPrime => (g • u).abs t = u.abs t) :=
      (AlgebraicPrime.locConst_abs (g.symm t)).map₂ (AlgebraicPrime.locConst_abs t) Eq
    exact all_marks (A := A) loc (ae.mono fun _ h => by rw [h]) v ev
  let v := AlgebraicPrime.base p
  have hv : v.p = p := AlgebraicPrime.base_p (.inr p.property)
  obtain ⟨w, ew, ne⟩ := another_place v (hv.symm ▸ p.property)
  exact ne (fixed_unique ng (all w (ew.trans hv)) (all v hv))

theorem stable_relabel {a : ℕ → GalQ} (h : Tied A c γ) (big : 5 ≤ p.val)
    (ok : Stable γ c A p) (also : Stable γ c (relabelZones a A) p) : a p = 1 := by
  have same := h.ord_eq p big
  have m := (zone_criterion h.isMatch A p same).mp ok
  have n := (zone_criterion h.isMatch (relabelZones a A) p
    (by rw [relabel_primes]; exact same)).mp also
  by_contra ne
  apply no_fixed_marks A p ne
  rw [← law_eq same] at m n
  filter_upwards [m, n, relabel_mark a A p] with y u v e
  exact e.symm.trans (realizes_unique v u)

theorem exact_tied (h : Tied A c γ) (k : Motives.Conductors.Matches δ c)
    (exactly : ∀ p : Nat.Primes, 5 ≤ p.val → Stable δ c A p) : Tied A c δ := by
  refine ⟨k, matches_onto k, h.ord_eq, fun q b => ?_⟩
  filter_upwards [exactly q b] with x hx v hv z m t
  exact ⟨_, hx v hv z m t, by simp⟩

/-- For each p at least five one can keep the curve, projection and
all prime divisors, yet arrange that no projection allowed by Tied for
the new zones is stable there. -/
theorem weak_insufficient (h : Tied A c γ) (p : Nat.Primes) (big : 5 ≤ p.val) :
    ∃ B : Zones L, B.primes = A.primes ∧ Tied B c γ ∧
      (∀ ρ : Z →ₜ* GalQ, Tied B c ρ → ¬ Stable ρ c B p) ∧
      ¬ ∃ ρ : Z →ₜ* GalQ, Motives.Conductors.Matches ρ c ∧
        ∀ q : Nat.Primes, 5 ≤ q.val → Stable ρ c B q := by
  suffices w : ∃ B : Zones L, B.primes = A.primes ∧ Tied B c γ ∧ ¬ Stable γ c B p by
    obtain ⟨B, e, t, bad⟩ := w
    have fails (ρ : Z →ₜ* GalQ) (u : Tied B c ρ) : ¬ Stable ρ c B p := by
      rw [tied_unique u t]
      exact bad
    exact ⟨B, e, t, fails, fun ⟨ρ, k, ok⟩ => fails ρ (exact_tied t k ok) (ok p big)⟩
  by_cases st : Stable γ c A p
  · obtain ⟨v, ev⟩ : ∃ v : AlgebraicPrime, v.p = p := ⟨_, AlgebraicPrime.base_p (.inr p.property)⟩
    obtain ⟨g, ig, ng⟩ := inertia_nontrivial (v := v) (by rw [ev]; exact p.property)
    let a (n : ℕ) := if n = p.val then g else 1
    have le (q : Nat.Primes) (_ : 5 ≤ q.val) : a q ∈ Motives.inertia q := by
      by_cases eq : q.val = p.val
      · unfold a
        rw [ite_eq_left eq, eq, ← ev]
        exact subset_closure (Subgroup.subset_closure ig.isInertia)
      · unfold a
        rw [ite_eq_right eq]
        exact one_mem _
    exact ⟨_, relabel_primes a A, relabel_tied h le,
      fun k => ng (by simpa [a] using stable_relabel h big st k)⟩
  exact ⟨A, rfl, h, st⟩

end ReturnComparison.Gaussian
