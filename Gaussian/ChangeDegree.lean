import Gaussian.LambdaCompatibility
import GaussianModel.Foundations.Motives.Conductors.EulerFactors

/-! Reinterpret any unramified test in a second field fixed by the
same Galois element. The fields need not be nested. The local elements
and the absolute prime stay unchanged. -/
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

variable {L : Type} [Field L] [NumberField L] {η : L →+* Qb} {ι : K →+* L}

theorem clear_degree {P : Ideal (𝓞 Qb)} {q f : ℕ}
    (mx : P.IsMaximal) (l : (p.val : 𝓞 Qb) ∈ P) (e : q = p.val ^ f)
    (u : Deg P q σ (-(m : ℤ))) (z : 𝓞 Qb) :
    (σ • z) ^ q ^ m - z ∈ P := by
  have := Fact.mk p.property
  have : CharP (𝓞 Qb ⧸ P) p.val := (CharP.charP_iff_prime_eq_zero p.property).mpr
    (by simpa using Ideal.Quotient.eq_zero_iff_mem.mpr l)
  obtain ⟨a,b,h,k⟩ := u
  have r : b = m+a := by omega
  have v := Ideal.Quotient.eq_zero_iff_mem.mpr (k z)
  rw [map_sub,sub_eq_zero,map_pow,map_pow,r,pow_add,pow_mul] at v
  rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero,map_pow]
  apply iterateFrobenius_inj _ p.val (f * a)
  rw [iterateFrobenius_def,iterateFrobenius_def,pow_mul,← e]
  exact v

theorem branch_degree (s : Test ε) :
    ∃ j : ℕ, ∀ a : 𝓞 Qb, (s.σ • a) ^ s.p.val ^ j - a ∈ s.P := by
  obtain ⟨f,_,_,e⟩ := exists_pnorm_eq_pow (mem_primesAbove.mp s.above)
  refine ⟨f * s.m,fun a => ?_⟩
  rw [pow_mul,← e]
  exact clear_degree s.mx s.lies e s.degree a

theorem Test.retarget (s : Test ε) (η : L →+* Qb)
    (fixed : ∀ a, s.σ (η a) = η a) :
    ∃ t : Test η, t.p = s.p ∧ t.P = s.P ∧ t.σ = s.σ ∧ t.c = s.c := by
  obtain ⟨w,k⟩ := exists_below η s.mx s.lies
  have m : (s.p.val : 𝓞 L) ∈ w.asIdeal := (k _).mpr (by rw [map_natCast]; exact s.lies)
  have := s.mx
  have := Fact.mk s.p.property
  have : CharP (𝓞 Qb ⧸ s.P) s.p.val := (CharP.charP_iff_prime_eq_zero s.p.property).mpr
    (by simpa using Ideal.Quotient.eq_zero_iff_mem.mpr s.lies)
  obtain ⟨f,l,d,_⟩ := GaussianFoundations.Motives.Conductors.exists_degree
    s.p.property w m (𝓞 Qb ⧸ s.P)
  obtain ⟨j,r⟩ := branch_degree s
  have v : f ∣ j := by
    apply (d j).mpr
    intro z
    rw [k,map_sub,map_pow]
    have e : s.σ • RingOfIntegers.mapRingHom η z = RingOfIntegers.mapRingHom η z :=
      RingOfIntegers.ext (fixed z)
    simpa only [e] using r (RingOfIntegers.mapRingHom η z)
  obtain ⟨i,rfl⟩ := v
  have q : Deg s.P w.asIdeal.absNorm s.σ (-(i : ℤ)) :=
    ⟨0,i,by simp,fun z => by simpa only [l,← pow_mul,pow_zero,pow_one] using r z⟩
  exact ⟨⟨w,s.p,s.P,s.mx,s.lies,k,s.σ,fixed,i,q,s.c⟩,rfl,rfl,rfl,rfl⟩

end Parameters

end ReturnComparison.Gaussian
