import Gaussian.Schur

/-! Split places equipped with a residue test for a single sheet. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory NumberField MulAction
open scoped Classical

variable {a : 𝓞 Qbar} {v : AlgebraicPrime}

def affine (n : ℤ) (a : 𝓞 Qbar) := 1 + (n : 𝓞 Qbar) * a

theorem affine_smul (g : GalQ) (n : ℤ) (a : 𝓞 Qbar) :
    g • affine n a = affine n (g • a) := by
  have e : g • (n : 𝓞 Qbar) = n :=
    map_intCast (MulSemiringAction.toRingHom GalQ (𝓞 Qbar) g) n
  rw [affine, smul_add, smul_one, smul_mul', e, affine]

structure SplitTest (a : 𝓞 Qbar) (v : AlgebraicPrime) (n : ℤ) : Prop where
  prime : v.p.Prime
  odd : v.p ≠ 2
  zero : affine n a ∈ v.ideal prime
  unique : ∀ k : GalQ, k • affine n a ∈ v.ideal prime → k • a = a

theorem int_divides_mem {I : Ideal (𝓞 Qbar)} {b d : ℤ} (dvd : b ∣ d)
    (h : (b : 𝓞 Qbar) ∈ I) : (d : 𝓞 Qbar) ∈ I := by
  obtain ⟨k, rfl⟩ := dvd
  rw [Int.cast_mul]
  exact I.mul_mem_right _ h

theorem split_away (na : a ≠ 0) {q : ℕ} (nq : q ≠ 0) :
    ∃ (v : AlgebraicPrime) (n : ℤ), v.p ≠ q ∧ SplitTest a v n := by
  obtain ⟨m, nm, good⟩ := difference_multiple a
  let M := 2 * (q : ℤ) * m
  have nM : M ≠ 0 := by simp [M, nm, nq]
  obtain ⟨v, hp, k, h⟩ := find_prime na nM
  let n := M * k
  have ip : (v.ideal hp).IsPrime := inferInstance
  have bad : (n : 𝓞 Qbar) ∉ v.ideal hp := by
    intro mem
    have hh := (v.ideal hp).sub_mem h ((v.ideal hp).mul_mem_right a mem)
    apply ip.one_notMem
    simpa only [n, add_sub_cancel_right] using hh
  have nd {d : ℕ} (hd : (d : ℤ) ∣ M) : v.p ≠ d := by
    intro eq
    have mem : ((d : ℤ) : 𝓞 Qbar) ∈ v.ideal hp := by
      rw [← eq, Int.cast_natCast]
      exact AlgebraicPrime.p_mem_ideal hp
    exact bad (int_divides_mem (dvd_mul_of_dvd_left hd k) mem)
  refine ⟨v, n, nd (by unfold M; apply dvd_mul_of_dvd_left; simp),
    hp, nd (by unfold M; apply dvd_mul_of_dvd_left; simp), h, ?_⟩
  intro g hg
  rw [affine_smul] at hg
  have x : (n : 𝓞 Qbar) * (g • a - a) ∈ v.ideal hp := by
    rw [mul_sub]
    simpa only [affine, n, add_sub_add_left_eq_sub] using (v.ideal hp).sub_mem hg h
  by_contra ne
  have d := good g ne
  exact bad (int_divides_mem (dvd_mul_of_dvd_left (dvd_mul_left _ _) k)
    ((v.ideal hp).mem_of_dvd d ((ip.mem_or_mem x).resolve_left bad)))

theorem split_fixes {n : ℤ} (split : SplitTest a v n) (norm : (stabilizer GalQ a).Normal)
    (g : GalQ) : v.frob • g • a = g • a := by
  have e := red_power split.prime
    (show v.frob ∈ slice (localGroup v split.prime) ((1 : ℕ) : ℤ) by
      simpa using (local_first split.prime).mpr (AlgebraicPrime.isFrob_frob split.prime))
    (affine n a)
  have eq : red v split.prime (affine n a) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr split.zero
  rw [eq, pow_one, zero_pow split.prime.ne_zero] at e
  have mem : v.frob ∈ stabilizer GalQ a :=
    split.unique v.frob (Ideal.Quotient.eq_zero_iff_mem.mp e)
  have x := norm.conj_mem _ mem g⁻¹
  rw [mem_stabilizer_iff, inv_inv, mul_smul, mul_smul] at x
  simpa using congrArg (g • ·) x

end ReturnComparison.Gaussian
