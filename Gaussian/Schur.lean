import Gaussian.Generator
import Gaussian.Mixed

/-! An elementary supply of places separating all conjugates of an
integral primitive element, outside any prescribed integer. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory NumberField MulAction Polynomial
open GaussianFoundations.Motives.Arithmetic (exists_int_of_fixed)
open scoped Classical

theorem norm_integer (a : 𝓞 Qbar) (n : ℤ) :
    ∃ d : ℤ, (d : 𝓞 Qbar) =
      ∏ b ∈ (integral_orbit_finite a).toFinset, (1 + (n : 𝓞 Qbar) * b) := by
  let s := (integral_orbit_finite a).toFinset
  let y := ∏ b ∈ s, (1 + (n : 𝓞 Qbar) * b)
  have f (g : GalQ) : g • y = y := by
    have e (b : 𝓞 Qbar) : b ∈ s ↔ g • b ∈ s := by
      simp only [s, Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨g * k, mul_smul ..⟩
      · rintro ⟨k, hk⟩
        change k • a = g • b at hk
        exact ⟨g⁻¹ * k, by change (g⁻¹ * k) • a = b; rw [mul_smul, hk, inv_smul_smul]⟩
    unfold y
    rw [Finset.smul_prod']
    exact Finset.prod_equiv (toPerm g) e fun b _ => by
      have eq : g • (n : 𝓞 Qbar) = n := map_intCast (MulSemiringAction.toRingHom GalQ (𝓞 Qbar) g) n
      simp [smul_mul', eq]
  obtain ⟨d, hd⟩ := exists_int_of_fixed y.property (fun g => congrArg Subtype.val (f g))
  exact ⟨d, RingOfIntegers.ext hd⟩

theorem norm_not_unit {a : 𝓞 Qbar} (na : a ≠ 0) {M : ℤ} (nM : M ≠ 0) :
    ∃ k d : ℤ, (d : 𝓞 Qbar) =
      ∏ b ∈ (integral_orbit_finite a).toFinset, (1 + ((M * k : ℤ) : 𝓞 Qbar) * b) ∧
      d.natAbs ≠ 1 := by
  let s := (integral_orbit_finite a).toFinset
  let P : Polynomial Qbar := ∏ b ∈ s, (1 + C (M : Qbar) * X * C (b : Qbar))
  by_contra! bad
  have eq : P ^ 2 = 1 := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective
      (Int.cast_injective (α := Qbar))).mono ?_
    rintro _ ⟨k, rfl⟩
    obtain ⟨d, h⟩ := norm_integer a (M * k)
    have one : d.natAbs = 1 := bad k d h
    have e : eval (k : Qbar) P = (d : Qbar) := by
      change _ = ((d : 𝓞 Qbar) : Qbar)
      rw [h]
      simp [P, s, eval_prod]
    simp only [Set.mem_ofPred_eq, eval_pow, e, eval_one]
    rcases Int.natAbs_eq_iff.mp one with h | h <;> simp [h]
  have nm : (M : Qbar) ≠ 0 := by exact_mod_cast nM
  have nz : (a : Qbar) ≠ 0 := fun h => na (RingOfIntegers.ext h)
  have root : eval (-(M : Qbar)⁻¹ * (a : Qbar)⁻¹) P = 0 := by
    unfold P
    rw [eval_prod]
    apply Finset.prod_eq_zero (i := a)
    · exact (integral_orbit_finite a).mem_toFinset.mpr (mem_orbit_self a)
    · simp only [eval_add, eval_one, eval_mul, eval_X, eval_C]
      field_simp
      ring
  have o := congrArg (eval (-(M : Qbar)⁻¹ * (a : Qbar)⁻¹)) eq
  rw [eval_pow, root, zero_pow (by decide : 2 ≠ 0), eval_one] at o
  exact zero_ne_one o

theorem find_prime {a : 𝓞 Qbar} (na : a ≠ 0) {M : ℤ} (nM : M ≠ 0) :
    ∃ (v : AlgebraicPrime) (hp : v.p.Prime) (k : ℤ),
      1 + ((M * k : ℤ) : 𝓞 Qbar) * a ∈ v.ideal hp := by
  obtain ⟨k, d, h, big⟩ := norm_not_unit na nM
  obtain ⟨p, prime, div⟩ := Nat.exists_prime_and_dvd big
  obtain ⟨v, rfl⟩ : ∃ v : AlgebraicPrime, v.p = p :=
    ⟨_, AlgebraicPrime.base_p (.inr prime)⟩
  have mem : (d : 𝓞 Qbar) ∈ v.ideal prime := by
    apply (v.ideal prime).mem_of_dvd _ (AlgebraicPrime.p_mem_ideal prime)
    have dvd : (v.p : ℤ) ∣ d := by
      rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast]
      exact div
    obtain ⟨w, hw⟩ := dvd
    exact ⟨(w : 𝓞 Qbar), by rw [hw]; push_cast; rfl⟩
  rw [h, ← Ideal.Quotient.eq_zero_iff_mem, map_prod, Finset.prod_eq_zero_iff] at mem
  obtain ⟨b, hb, eq⟩ := mem
  obtain ⟨g, rfl⟩ := (integral_orbit_finite a).mem_toFinset.mp hb
  refine ⟨(g.symm : GalQ) • v, prime, k, ?_⟩
  rw [AlgebraicPrime.mem_ideal]
  have lt := AlgebraicPrime.mem_ideal.mp (Ideal.Quotient.eq_zero_iff_mem.mp eq)
  have e : algebraMap (𝓞 Qbar) Qbar (g • a) = g a := rfl
  simp [e] at lt ⊢
  exact lt


end ReturnComparison.Gaussian
