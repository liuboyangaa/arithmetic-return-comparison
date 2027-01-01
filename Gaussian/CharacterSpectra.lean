import Gaussian.TestPowers
import GaussianModel.LanglandsGroup.AutomorphicForms.RepresentationOperations.UnitarySpectra

/-! Positive characters determine their spectra. Realize polynomial
operations using the original representation functors. -/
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

theorem full_spectrum (χ : positive G) :
    ∃! b : G → Multiset ℂ, ∀ g j, χ.val (g ^ j) = powerSum (b g) j := by
  obtain ⟨d,ρ,rfl⟩ := exists_rep χ
  have f := LanglandsGroupTheory.Forms.trace_pow ((Submonoid.subtype _).comp ρ.toMonoidHom)
  refine ⟨_,f,fun u h => funext fun g => ?_⟩
  exact GaussianFoundations.Motives.Arithmetic.eq_of_power_sums fun j =>
    (h g j).symm.trans (f g j)

def weights (χ : positive G) := (full_spectrum χ).exists.choose

theorem trace_weights (χ : positive G) (g : G) (j : ℕ) :
    χ.val (g ^ j) = powerSum (weights χ g) j := (full_spectrum χ).exists.choose_spec g j

theorem weights_spec (χ : positive G) : IsSpectrum (weights χ) :=
  ⟨_,χ.val,χ.property.choose_spec,trace_weights χ⟩

def from_spectrum {b : G → Multiset ℂ} (s : IsSpectrum b) : positive G := by
  refine ⟨fun g => (b g).sum,?_⟩
  obtain ⟨d,f,h,k⟩ := s
  exact ⟨d,h.of_eq rfl fun g => by simpa [powerSum] using k g 1⟩

def transform (Φ : Multiset ℂ → Multiset ℂ)
    (h : ∀ a : G → Multiset ℂ, IsSpectrum a → IsSpectrum (fun g => Φ (a g)))
    (χ : positive G) : positive G :=
  from_spectrum (h _ (weights_spec χ))

def polynomialOp (t : IsFunctor Φ) (χ : positive G) :=
  transform Φ (G := G) (fun _ a => a.functor t) χ

def contragredient (χ : positive G) :=
  transform (fun b => b.map (·⁻¹)) (G := G) (fun _ a => a.dual) χ

end Parameters

end ReturnComparison.Gaussian
