import Gaussian.DiagramMaps
import Reciprocity.LocalLanglands.Compatibility.Interface

/-! The final local Langlands interface uses negative degrees for
Satake tests. Its Weil condition is written with the residue norm
rather than the rational prime. We check the change of degree before
using the Galois projection of a local element. -/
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

theorem prime_hit (D : Datum) (p : Nat.Primes) (P : Ideal (𝓞 Qb))
    (mx : P.IsMaximal) (a : (p.val : 𝓞 Qb) ∈ P) :
    ∃ x, D.prime p x = P := by
  have := (D.max p).1
  obtain ⟨g,e⟩ := exists_smul_prime p.property a (D.max p).2
  obtain ⟨x,h⟩ := D.onto g
  refine ⟨x,?_⟩
  ext z
  change D.gal x • z ∈ D.P p ↔ _
  rw [h,e,Ideal.smul_mem_pointwise_smul_iff]

theorem prime_over (D : Datum) (p : Nat.Primes) (x : D.Z) :
    (D.prime p x).IsMaximal ∧ (p.val : 𝓞 Qb) ∈ D.prime p x := by
  have := (D.max p).1
  constructor
  · exact Ideal.comap_isMaximal_of_surjective _
      (fun z => ⟨(D.gal x)⁻¹ • z,smul_inv_smul _ _⟩)
  · rw [Datum.prime,Ideal.mem_comap,map_natCast]
    exact (D.max p).2

theorem residue_norm (w : D.Weil ε v p x σ i) :
    v.asIdeal.absNorm = p.val ^ v.asIdeal.inertiaDeg ℤ := by
  have m : (p.val : 𝓞 K) ∈ v.asIdeal :=
    (w.1 _).mpr (by rw [map_natCast]; exact (prime_over D p x).2)
  have := liesOver p.property m
  simpa using (Ideal.natAbs_pow_inertiaDeg (p.val : ℤ) v.asIdeal).symm

theorem change_degree (w : D.Weil ε v p x σ i) :
    Deg (D.P p) p (D.gal x * σ * (D.gal x)⁻¹) (v.asIdeal.inertiaDeg ℤ * i) := by
  have l := w.2.2
  rw [residue_norm w] at l
  obtain ⟨a,b,rfl,k⟩ := l
  refine ⟨v.asIdeal.inertiaDeg ℤ * a,v.asIdeal.inertiaDeg ℤ * b,by simp [mul_sub],?_⟩
  intro z
  have h := k ((D.gal x)⁻¹ • z)
  rw [Datum.prime,Ideal.mem_comap] at h
  change D.gal x • _ ∈ D.P p at h
  simpa only [mul_smul,smul_sub,smul_pow',smul_inv_smul,pow_mul] using h

theorem projects_loc (w : D.Weil ε v p x σ i) (c : SU2) :
    D.gal (D.loc p x σ c) = σ := by
  simp only [Datum.loc,map_mul,map_inv,D.s_gal,mul_one,D.w_gal _ _ _ (change_degree w)]
  group

theorem loc_in_field (w : D.Weil ε v p x σ i) (c : SU2) : D.H ε (D.loc p x σ c) :=
  fun a => by rw [projects_loc w]; exact w.2.1 a

end Parameters

end ReturnComparison.Gaussian
