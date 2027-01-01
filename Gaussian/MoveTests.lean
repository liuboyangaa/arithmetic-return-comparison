import Gaussian.RestrictTests

/-! Transport of tests, including the signs in the source's
conjugation and negative Frobenius conventions. -/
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

variable {η : K →+* Qb} {d : GQ} {g : D.Z}

theorem prime_move (p : Nat.Primes) (x : D.Z) (e : D.gal g = d) :
    D.prime p (x * g⁻¹) = d • D.prime p x := by
  ext a
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  change D.gal (x * g⁻¹) • a ∈ D.P p ↔ D.gal x • (d⁻¹ • a) ∈ D.P p
  rw [map_mul,map_inv,e,mul_smul]

theorem loc_move (p : Nat.Primes) (x : D.Z) (σ : GQ) (c : SU2) (e : D.gal g = d) :
    D.loc p (x * g⁻¹) (d * σ * d⁻¹) c = g * D.loc p x σ c * g⁻¹ := by
  rw [Datum.loc,Datum.loc,map_mul,map_inv,e]
  have q : D.gal x * d⁻¹ * (d * σ * d⁻¹) * (D.gal x * d⁻¹)⁻¹ =
      D.gal x * σ * (D.gal x)⁻¹ := by group
  rw [q]
  group

theorem deg_move {P : Ideal (𝓞 Qb)} {q : ℕ} (r : Deg P q σ i) (d : GQ) :
    Deg (d • P) q (d * σ * d⁻¹) i := by
  obtain ⟨a,b,e,t⟩ := r
  refine ⟨a,b,e,fun z => ?_⟩
  have l := Ideal.smul_mem_pointwise_smul d _ _ (t (d⁻¹ • z))
  simpa only [mul_smul,smul_sub,smul_pow',smul_inv_smul] using l

def Test.move (s : Test η) (d : GQ) (k : ∀ a, d (η a) = ε a)
    (mx : (d • s.P).IsMaximal) : Test ε where
  v := s.v
  p := s.p
  P := d • s.P
  mx := mx
  lies := GaussianFoundations.Motives.Arithmetic.natCast_mem_smul s.lies d
  below a := by
    have f : RingOfIntegers.mapRingHom ε a = d • RingOfIntegers.mapRingHom η a :=
      RingOfIntegers.ext (k a).symm
    rw [f,Ideal.smul_mem_pointwise_smul_iff,s.below]
  σ := d * s.σ * d⁻¹
  fixes a := by rw [← k a,AlgEquiv.mul_apply,AlgEquiv.mul_apply,show d⁻¹ (d (η a)) = η a from d.symm_apply_apply _,s.fixes]
  m := s.m
  degree := deg_move s.degree d
  c := s.c

def conjugateMap (g : D.Z) (k : ∀ a, D.gal g (η a) = ε a) : fieldGroup D η →ₜ* fieldGroup D ε :=
  ⟨MonoidHom.mk' (fun x => ⟨g * x.val * g⁻¹,fun a => by
    rw [map_mul,map_mul,map_inv,← k a,AlgEquiv.mul_apply,AlgEquiv.mul_apply,
      show (D.gal g)⁻¹ (D.gal g (η a)) = η a from (D.gal g).symm_apply_apply _,x.property a]⟩)
      (fun _ _ => Subtype.ext (by simp [mul_assoc])),
    Continuous.subtype_mk (by fun_prop) _⟩

def moveChars (g : D.Z) (k : ∀ a, D.gal g (η a) = ε a) :
    positive (fieldGroup D ε) →+* positive (fieldGroup D η) where
  toFun χ := ⟨χ.val ∘ conjugateMap g k,χ.property.imp fun _ l =>
    l.comp (conjugateMap g k).toMonoidHom (conjugateMap g k).continuous⟩
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

end Parameters

end ReturnComparison.Gaussian
