import Gaussian.LawsComparison

/-! The table may equally be tested away from finitely many rational
primes, uniformly over their extensions to the number field. -/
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

theorem Test.above (s : Test ε) : s.v ∈ primesAbove K s.p := by
  rw [mem_primesAbove,s.below,map_natCast]
  exact s.lies

theorem Test.prime_unique (s : Test ε) (h : s.v ∈ primesAbove K p) : s.p = p := by
  obtain ⟨i,m,_,e⟩ := exists_pnorm_eq_pow (mem_primesAbove.mp s.above)
  obtain ⟨j,_,_,f⟩ := exists_pnorm_eq_pow (mem_primesAbove.mp h)
  exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq s.p.property p.property).mp
    (s.p.property.dvd_of_dvd_pow ((e.symm.trans f) ▸ dvd_pow_self _ m.ne')))

theorem tests_rational {Q : Test ε → Prop} :
    (∀ᶠ s in tests ε, Q s) ↔
      ∀ᶠ p : Nat.Primes in cofinite, ∀ s : Test ε, s.p = p → Q s := by
  rw [tests,eventually_comap,← eventually_primesAbove]
  constructor
  · exact fun h => h.mono fun p l s e => l _ (e ▸ s.above) s rfl
  · refine fun h => h.mono fun p l v m s e => l s (s.prime_unique ?_)
    rwa [e]

theorem recordings_eq : recording D ε χ = recording D' ε ψ ↔
    ∀ᶠ p : Nat.Primes in cofinite, ∀ s : Test ε, s.p = p →
      χ.val (s.value D) = ψ.val (s.value D') :=
  Germ.coe_eq.trans tests_rational

theorem exists_below (ε : K →+* Qb) {P : Ideal (𝓞 Qb)} (mx : P.IsMaximal)
    (l : (p.val : 𝓞 Qb) ∈ P) :
    ∃ v : Pl K, ∀ a : 𝓞 K, a ∈ v.asIdeal ↔ RingOfIntegers.mapRingHom ε a ∈ P := by
  have k : P.comap (RingOfIntegers.mapRingHom ε) ≠ ⊥ := by
    intro e
    have m : (p.val : 𝓞 K) ∈ P.comap (RingOfIntegers.mapRingHom ε) := by
      rw [Ideal.mem_comap,map_natCast]; exact l
    rw [e,Ideal.mem_bot] at m
    exact (Nat.cast_ne_zero.mpr p.property.ne_zero) m
  exact ⟨⟨_,Ideal.comap_isPrime _ _,k⟩,fun _ => Iff.rfl⟩

end Parameters

end ReturnComparison.Gaussian
