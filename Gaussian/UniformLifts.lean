import Gaussian.PrescribedCriterion

/-! The reverse transfer of a single field character needs
agreement for all lifts on a cofinite set, without any fieldwise
automorphic correspondence for the two groups. -/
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


def UniformLifts {D D' : Datum} {K : Type} [Field K] [NumberField K] {ε : K →+* Qb}
    (χ : positive (fieldGroup D ε)) (ψ : positive (fieldGroup D' ε)) : Prop :=
    ∀ᶠ p : Nat.Primes in cofinite, ∀ s : Test ε, s.p = p →
      ∀ x : D.Z, ∀ y : D'.Z, ∀ e : D.prime s.p x = s.P, ∀ f : D'.prime s.p y = s.P,
        χ.val (s.lift x e) = ψ.val (s.lift y f)

theorem move_uniform
    (g : D.Z) (g' : D'.Z) (a : D.gal g = d) (a' : D'.gal g' = d)
    (k : ∀ u, d (η u) = ε u) (r : UniformLifts χ ψ) :
    recording D η (moveChars g (fun u => by rw [a,k]) χ) =
      recording D' η (moveChars g' (fun u => by rw [a',k]) ψ) := by
  apply recordings_eq.mpr
  filter_upwards [r] with p b s t
  have m : D.prime s.p (s.choice D * g⁻¹) = d • s.P := by
    rw [prime_move _ _ a,s.prime_choice]
  have m' : D'.prime s.p (s.choice D' * g'⁻¹) = d • s.P := by
    rw [prime_move _ _ a',s.prime_choice]
  have mx : (d • s.P).IsMaximal := m ▸ (prime_over D _ _).1
  let u := s.move d k mx
  have e : u.lift _ m = conjugateMap g (fun z => by rw [a,k]) (s.value D) :=
    Subtype.ext (loc_move _ _ _ _ a)
  have e' : u.lift _ m' = conjugateMap g' (fun z => by rw [a',k]) (s.value D') :=
    Subtype.ext (loc_move _ _ _ _ a')
  have y := b u t _ _ m m'
  rw [e,e'] at y
  exact y

end Parameters
end ReturnComparison.Gaussian
