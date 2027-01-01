import Gaussian.WeilCyclotomic

/-! Detect unsigned multiples of a residue degree using the action
on roots of unity of order coprime to the residue characteristic. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open LocalLanglandsTheory NumberField Function Filter
open WeilDeligneTheory
open CharactersWithLocalConditions (Fld Gal IsFrob exists_frob frob_pow)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate atPlace)
open GaussianFoundations.Ideles
open GaussianFoundations.Motives.Fields (layer)
open Parameters
open scoped Pointwise
variable {W : Candidate} {D D' : Datum} {k : Fld} [NumberField k]
    {φ : D.Z →ₜ* W.W} {φ' : D'.Z →ₜ* W.W}
variable {K : Type} [Field K] [NumberField K] {i : K →+* Qb} {e : D.Z ≃ₜ* D'.Z}

variable {p : Nat.Primes} {n m d a b f : ℕ} {u v : W.W} {ζ : Qb}

def ReadsDegree (W : Candidate) (p : Nat.Primes) (d : ℕ) (u : W.W) : Prop :=
  ∀ {n : ℕ} [NeZero n] {ζ : Qb}, IsPrimitiveRoot ζ n → ¬ p.val ∣ n →
    W.gal u⁻¹ ζ = ζ ^ p.val ^ d

theorem reads_test (l : ∀ z, W.gal (φ z) = D.gal z)
    (s : Test i) (e : s.v.asIdeal.absNorm = s.p.val ^ f) :
    ReadsDegree W s.p (f*s.m) (φ (s.value D).val) := by
  intro n _ ζ r nd
  let z : 𝓞 Qb := ⟨ζ,r.isIntegral (NeZero.pos _)⟩
  have hz : z ^ n = 1 := RingOfIntegers.ext r.1
  have := s.mx
  have : CharP (𝓞 Qb ⧸ s.P) s.p.val := (CharP.charP_iff_prime_eq_zero s.p.property).mpr
    (by simpa using Ideal.Quotient.eq_zero_iff_mem.mpr s.lies)
  have dn : (n : 𝓞 Qb) ∉ s.P := fun b =>
    nd ((CharP.cast_eq_zero_iff (𝓞 Qb ⧸ s.P) s.p.val _).mp
      (by simpa using Ideal.Quotient.eq_zero_iff_mem.mpr b))
  have a := Weights.Field.unity_eq_of_sub_mem
    (x := (s.σ • z)^s.v.asIdeal.absNorm^s.m) (y := z)
    (by rw [pow_right_comm,← smul_pow',hz,smul_one,one_pow]) hz dn
    (clear_degree s.mx s.lies e s.degree z)
  have b : s.σ ζ ^ s.v.asIdeal.absNorm ^ s.m = ζ := RingOfIntegers.ext_iff.mp a
  have j : D.gal (s.value D).val = s.σ := projects_loc (s.weil D) s.c
  rw [map_inv,l,j,pow_mul,← e]
  exact s.σ.symm_apply_eq.mpr (by rw [map_pow,b])

theorem reads_mul (r : ReadsDegree W p a u) (t : ReadsDegree W p b v) :
    ReadsDegree W p (a+b) (u*v) := by
  intro n _ ζ h nd
  rw [mul_inv_rev,map_mul,AlgEquiv.mul_apply,r h nd,map_pow,t h nd,pow_add,
    mul_comm (p.val ^ a),pow_mul]

theorem reads_zero (W : Candidate) (p : Nat.Primes) : ReadsDegree W p 0 1 := by
  intro n _ ζ _ _
  rw [inv_one,map_one,pow_zero,pow_one]
  rfl

end WeilDescent
end ReturnComparison.Gaussian
