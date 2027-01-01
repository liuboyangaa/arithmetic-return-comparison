import Gaussian.MoveParameters

/-! The tests are closed under all positive powers. This will allow
identities involving several character values on powers of one element
to be transported from one datum to another. -/
noncomputable section
namespace ReturnComparison.Gaussian
open NumberField Filter Matrix RamanujanSelberg LocalLanglandsTheory
open GaussianFoundations.Motives.Arithmetic (exists_smul_prime liesOver)
open scoped Pointwise Topology ComplexConjugate
open Spectrum
namespace Parameters

variable {D D' : Datum} {K : Type} [Field K] [NumberField K] {ε : K →+* Qb}
  {v : Pl K} {p : Nat.Primes} {x : D.Z} {σ : GQ} {i : ℤ} {c : SU2}
  {n m : ℕ}

open Maass.Legs (primesAbove mem_primesAbove eventually_primesAbove exists_pnorm_eq_pow)
variable {χ : positive (fieldGroup D ε)} {ψ : positive (fieldGroup D' ε)}

theorem deg_mul {P : Ideal (𝓞 Qb)} {q : ℕ} {τ : GQ} {j : ℤ}
    (u : Deg P q σ i) (w : Deg P q τ j) : Deg P q (σ * τ) (i+j) := by
  obtain ⟨a,b,rfl,h⟩ := u
  obtain ⟨c,d,rfl,k⟩ := w
  refine ⟨a+c,b+d,by push_cast; ring,fun z => ?_⟩
  let f := Ideal.Quotient.mk P
  have l : (f (σ • (τ • z))) ^ (q^b) = (f (τ • z)) ^ (q^a) := by
    simpa only [map_sub,map_pow,sub_eq_zero,f] using
      Ideal.Quotient.eq_zero_iff_mem.mpr (h (τ • z))
  have r : (f (τ • z)) ^ (q^d) = (f z) ^ (q^c) := by
    simpa only [map_sub,map_pow,sub_eq_zero,f] using
      Ideal.Quotient.eq_zero_iff_mem.mpr (k z)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub,sub_eq_zero,map_pow,map_pow,mul_smul,pow_add,pow_add,pow_mul]
  change (f (σ • (τ • z)) ^ q ^ b) ^ q ^ d = (f z) ^ (q^a*q^c)
  rw [l,← pow_mul,mul_comm (q^a),pow_mul,r,← pow_mul,mul_comm]

theorem deg_pow {P : Ideal (𝓞 Qb)} {q : ℕ} (l : Deg P q σ i) (j : ℕ) :
    Deg P q (σ ^ j) (j * i) := by
  induction j with
  | zero => simpa using degree_zero P q
  | succ j ih => simpa [pow_succ,add_mul] using deg_mul ih l

theorem w_pow (l : Deg (D.P p) p σ i) (j : ℕ) : D.w p (σ ^ j) = (D.w p σ) ^ j := by
  induction j with
  | zero =>
    have e := D.w_mul p _ _ _ _ (degree_zero _ _) (degree_zero _ _)
    simp only [pow_zero,mul_one] at *
    exact mul_eq_left.mp e.symm
  | succ j ih => rw [pow_succ,D.w_mul _ _ _ _ _ (deg_pow l j) l,ih,pow_succ]

theorem loc_pow (w : D.Weil ε v p x σ i) (c : SU2) (j : ℕ) :
    D.loc p x (σ ^ j) (c ^ j) = (D.loc p x σ c) ^ j := by
  have l := change_degree w
  have t : Commute (D.w p (D.gal x * σ * (D.gal x)⁻¹)) (D.s p c) := D.comm _ _ _ _ l
  rw [Datum.loc,Datum.loc,← conj_pow,w_pow l,map_pow,← t.mul_pow]
  simpa only [inv_inv] using (conj_pow (a := x⁻¹) (b := D.w p (D.gal x * σ * (D.gal x)⁻¹) * D.s p c) (i := j)).symm

def Test.power (s : Test ε) (j : ℕ) : Test ε where
  v := s.v
  p := s.p
  P := s.P
  mx := s.mx
  lies := s.lies
  below := s.below
  σ := s.σ ^ j
  fixes a := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ,AlgEquiv.mul_apply,s.fixes,ih]
  m := j * s.m
  degree := by simpa using deg_pow s.degree j
  c := s.c ^ j

theorem power_value (s : Test ε) (D : Datum) (j : ℕ) :
    (s.power j).value D = s.value D ^ j :=
  Subtype.ext (loc_pow (s.weil D) s.c j)

theorem power_match (r : recording D ε χ = recording D' ε ψ) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ s : Test ε, s.p = p →
      ∀ j : ℕ, χ.val (s.value D ^ j) = ψ.val (s.value D' ^ j) := by
  filter_upwards [recordings_eq.mp r] with p k s e j
  rw [← power_value,← power_value]
  exact k (s.power j) e

end Parameters

end ReturnComparison.Gaussian
