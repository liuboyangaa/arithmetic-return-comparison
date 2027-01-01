import Gaussian.Mixed
import Gaussian.Transfer

/-! The reverse implication at a ramified Euler factor. A nonzero term
supplies an absolute lift, including in the non-normal case. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory ShtukaTheory.Abelian.Reference NumberField IsDedekindDomain
open GaussianFoundations.HeckeCharacters₂ GaussianFoundations.Statement
open GaussianFoundations.Motives.Conductors (mangoldt_one)
open scoped Classical

variable {v : AlgebraicPrime} {g : GalQ} {j p : ℕ}

theorem local_of_residue (hp : v.p.Prime)
    (law : ∀ x : Qbar, IsIntegral ℤ x → v.abs (g x - x ^ v.p ^ j) < 1) :
    g ∈ slice (localGroup v hp) j := by
  rw [mem_local, zpow_natCast]
  refine ⟨hp, fun x hx => ?_⟩
  have k : v.frob ^ j • v = v := by simpa using frob_zpow_fixed hp j
  rw [← fixed_abs k, map_sub, AlgEquiv.mul_apply,
    show (v.frob ^ j) ((v.frob ^ j)⁻¹ (g x)) = g x from (v.frob ^ j).apply_symm_apply _]
  exact AlgebraicPrime.abs_sub_lt_trans hp (law _ hx)
    ((v.abs.map_sub _ _).trans_lt (Residue.frob_pow (AlgebraicPrime.isFrob_frob hp) j hx))

theorem local_conj (hp : v.p.Prime) (h : g ∈ slice (localGroup v hp) j) (a : GalQ) :
    a * g * a⁻¹ ∈ slice (localGroup (a • v) hp) j :=
  local_of_residue (v := a • v) (j := j) hp (fun _ hx => conjugate_power hp h a hx)

theorem somewhere_iff (hp : v.p.Prime) :
    Somewhere v.p j g ↔ g ∈ saturation (slice (localGroup v hp) j) := by
  constructor
  · rintro ⟨u, e, hu, k⟩
    obtain ⟨a, ha⟩ := AlgebraicPrime.exists_smul_eq e
    refine ⟨a * g * a⁻¹, ?_, a⁻¹, by group⟩
    subst v
    exact local_conj hu k a
  · rintro ⟨x, hx, a, rfl⟩
    exact ⟨a • v, rfl, hp, local_conj hp hx a⟩

theorem iterate_residue {J : Ideal (𝓞 Qbar)} {d : ℕ}
    (law : ∀ x : 𝓞 Qbar, g • x - x ^ d ∈ J)
    (n : ℕ) (x : 𝓞 Qbar) : g ^ n • x - x ^ d ^ n ∈ J := by
  apply Ideal.Quotient.eq.mp
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, Ideal.Quotient.eq.mpr (law _), map_pow, ih,
      ← map_pow, ← pow_mul, ← pow_succ]

theorem prime_power_lift (hp : p.Prime) (F : IntermediateField ℚ Qbar) [NumberField F]
    (hit : (powers F (p ^ j)).Nonempty) :
    ∃ g ∈ F.fixingSubgroup, Somewhere p j g := by
  obtain ⟨x, hx⟩ := hit
  have e := mem_powers.mp hx
  have m : (p : 𝓞 F) ∈ x.1.asIdeal := x.1.2.mem_of_pow_mem j (by
    rw [← Nat.cast_pow, ← e, size, Nat.cast_pow]
    exact Ideal.pow_mem_of_mem _ (Ideal.absNorm_mem _) _ x.2.pos)
  obtain ⟨⟨J, pr, lie⟩⟩ := x.1.asIdeal.nonempty_primesOver (S := 𝓞 Qbar)
  have pm : (p : 𝓞 Qbar) ∈ J := by
    simpa only [map_natCast] using (Ideal.mem_of_liesOver J x.1.asIdeal p).mp m
  obtain ⟨σ, hσ⟩ := Weights.Field.exists_frobenius_of_liesOver x.1 J
  let f : GalQ := σ.restrictScalars ℚ
  have fix : f ∈ F.fixingSubgroup :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun a ha => σ.commutes ⟨a, ha⟩
  have R : ∀ y : 𝓞 Qbar, f ^ x.2.val • y - y ^ p ^ j ∈ J := by
    rw [← e]
    exact iterate_residue (g := f) hσ _
  obtain ⟨u, rfl, k⟩ := (AlgebraicPrime.exists_pow_iff (σ := f ^ x.2.val) hp (p ^ j)).mp
    ⟨J, pr, pm, R⟩
  exact ⟨_, F.fixingSubgroup.pow_mem fix x.2.val, u, rfl, hp, local_of_residue hp k⟩

theorem all_residues_compact (hp : v.p.Prime) (j : ℕ) :
    IsCompact (slice (localGroup v hp) j) := by
  apply IsClosed.isCompact
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro σ n
  by_contra h
  apply n
  refine local_of_residue hp fun x hx => ?_
  by_contra bad
  apply h
  refine ⟨_, ?_, GaussianFoundations.Motives.GalQ.isOpen_apply x (σ x), rfl⟩
  intro τ e ht
  exact bad (by rw [← show τ x = σ x from e]; exact power_residue hp ht hx)

theorem positive_to_hit (hp : v.p.Prime) (F : IntermediateField ℚ Qbar) [NumberField F]
    (nz : (1 : Hecke F).mangoldt (v.p ^ j) ≠ 0) :
    Hits (slice (localGroup v hp) j) F.fixingSubgroup := by
  have h : (powers F (v.p ^ j)).Nonempty := by
    by_contra empty
    exact nz (by rw [mangoldt_one, Finset.not_nonempty_iff_eq_empty.mp empty, Finset.sum_empty])
  obtain ⟨x, hx, k⟩ := prime_power_lift hp F h
  obtain ⟨y, hy, a, e⟩ := (somewhere_iff hp).mp k
  exact ⟨y, hy, a, e ▸ hx⟩

end ReturnComparison.Gaussian
