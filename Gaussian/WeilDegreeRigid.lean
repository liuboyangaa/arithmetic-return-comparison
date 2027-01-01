import Gaussian.WeilDegree

/-! Equality of Artin classes fixes the observed degree independently
of the absolute primes used to represent those classes. -/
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

theorem degree_rigid (h : W.IsWeil)
    (s : u ∈ W.sub i) (t : v ∈ W.sub i) (k : W.artin i u = W.artin i v)
    (r : ReadsDegree W p a u) (d : ReadsDegree W p b v) : a = b := by
  let N := p.val * (p.val^a + p.val^b)
  have le : p.val^a + p.val^b ≤ N := Nat.le_mul_of_pos_left _ p.property.pos
  have z : ¬ p.val ∣ N + 1 :=
    fun q => p.property.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right p.val _)).mp q)
  obtain ⟨x,f⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (N+1)
  have g := artin_cyclotomic f h s t k
  rw [r f z,d f z] at g
  exact (pow_right_strictMono₀ p.property.one_lt).injective (f.pow_inj (by omega) (by omega) g)

theorem degree_opposite (h : W.IsWeil)
    (s : u ∈ W.sub i) (t : v ∈ W.sub i) (k : W.artin i u = (W.artin i v)⁻¹)
    (r : ReadsDegree W p a u) (d : ReadsDegree W p b v) : a = 0 ∧ b = 0 := by
  have q : W.artin i (u*v) = W.artin i 1 := by
    rw [(h.abelian _ _).mul _ s _ t,k,inv_mul_cancel]
    exact (map_one (recip h i)).symm
  have j := degree_rigid h (mul_mem s t) (one_mem _) q (reads_mul r d) (reads_zero W p)
  omega

end WeilDescent
end ReturnComparison.Gaussian
