import Gaussian.CharacterSpectra

/-! Preservation of exterior and symmetric powers in the original
matrix functor formalism. Nothing about these operations is required
of the comparison in the hypotheses. -/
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

open LanglandsGroupTheory.Forms LanglandsGroupTheory.Statement
variable {G : Type} [Group G] [TopologicalSpace G]
  {Φ : Multiset ℂ → Multiset ℂ}

theorem weights_match (e : recording D ε χ = recording D' ε ψ) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ s : Test ε, s.p = p →
      weights χ (s.value D) = weights ψ (s.value D') := by
  filter_upwards [power_match e] with p h s t
  apply GaussianFoundations.Motives.Arithmetic.eq_of_power_sums
  intro j
  exact (trace_weights χ _ j).symm.trans ((h _ t j).trans (trace_weights ψ _ j))

variable {e : Matching D D' ε}

theorem transform_compatible (h : Correspondence D' ε) (u : Preserves e)
    (Φ : Multiset ℂ → Multiset ℂ)
    (l : ∀ a : fieldGroup D ε → Multiset ℂ, IsSpectrum a → IsSpectrum (fun g => Φ (a g)))
    (r : ∀ a : fieldGroup D' ε → Multiset ℂ, IsSpectrum a → IsSpectrum (fun g => Φ (a g)))
    (χ : positive (fieldGroup D ε)) :
    e (transform Φ l χ) = transform Φ r (e χ) := by
  apply recording_injective h
  rw [u _,recordings_eq]
  filter_upwards [weights_match (u χ).symm] with p b s t
  exact congrArg (fun x => (Φ x).sum) (b s t)

theorem polynomial_compatible (h : Correspondence D' ε) (u : Preserves e)
    (t : IsFunctor Φ) (χ : positive (fieldGroup D ε)) :
    e (polynomialOp t χ) = polynomialOp t (e χ) :=
  transform_compatible h u Φ _ _ χ

theorem exterior_compatible (h : Correspondence D' ε) (u : Preserves e)
    (j : ℕ) (χ : positive (fieldGroup D ε)) :
    e (polynomialOp (isFunctor_exterior j) χ) = polynomialOp (isFunctor_exterior j) (e χ) :=
  polynomial_compatible h u _ _

theorem symmetric_compatible (h : Correspondence D' ε) (u : Preserves e)
    (j : ℕ) (χ : positive (fieldGroup D ε)) :
    e (polynomialOp (isFunctor_symmetric j) χ) = polynomialOp (isFunctor_symmetric j) (e χ) :=
  polynomial_compatible h u _ _

theorem dual_compatible (h : Correspondence D' ε) (u : Preserves e)
    (χ : positive (fieldGroup D ε)) :
    e (contragredient χ) = contragredient (e χ) :=
  transform_compatible h u _ _ _ χ

end Parameters

end ReturnComparison.Gaussian
