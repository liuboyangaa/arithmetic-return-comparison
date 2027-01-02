import Gaussian.ProjectComparison
import Gaussian.NativeKernel

/-! A common Weil quotient after discarding exactly the native
central isogeny kernels. No separation or projective lift is an input. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace Reduction
open WeilDescent WeilDescent.Native
open GeneralLinearForms.Unique (CentralIsogenyKernel Adapted)
open GaussianFoundations GaussianFoundations.Ideles
open QuaternionForms QuaternionForms.Weil QuaternionForms.Weil.Numbers
open GeneralLinearForms.MainStatements₂
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open GeneralLinearForms.Unique (Cpt Der Hilbert)
open RamanujanSelberg (Pl q)
open LocalLanglandsTheory NumberField Filter Function
open Parameters Realization Spectrum
open scoped Classical Pointwise ComplexConjugate
variable {W : Candidate} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
    {L M : Langlands} {A B : Cpt} {v : Pl K} {p : Nat.Primes} {n d m : ℕ}
    {P : Isobaric K} {x : L.Z} {σ : GQ}


open GeneralLinearForms.Unique (St_weil)
open GeneralLinearForms.MainStatements₂.LanglandsGroupUniqueness (TateLifts IsModel)
variable (s : Shape.Splitting L) (t : Shape.Splitting M)
    {φ : L.Z →ₜ* W.W} {ψ : M.Z →ₜ* W.W}


abbrev flat : Subgroup (Native.factor s) := CentralIsogenyKernel (Native.factor s)

theorem kills (u : Shape.Shape L) (h : W.IsWeil) (m : W.IsQuotient L φ) :
    ∀ x ∈ flat s, φ (sec (splitClock s) x) = 1 :=
  fun _ j => derived_kernel (splitClock s) (shape_over (splitClock s) u)
    h (original_link L m).gal j.1.2

theorem invisible (u : Shape.Shape L) (h : W.IsWeil) (m : W.IsQuotient L φ) :
    ∀ x ∈ flat s, (splitClock s).γ x = 1 := by
  intro x j
  have b := (splitClock s).gal (sec (splitClock s) x)
  rw [sec_val] at b
  refine b.trans (((original_link L m).gal _).symm.trans ?_)
  rw [kills s u h m x j,map_one]

theorem isogenous (a : Foundations ℚ) (r : FiniteLaws L ℚ) (q : FiniteLaws M ℚ)
    (u : Shape.Shape L) (v : Shape.Shape M)
    (h : W.IsWeil) (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ) :
    GeneralLinearForms.Unique.Isogenous (splitClock s).frobenius (splitClock t).frobenius
      (splitClock s).γ (splitClock t).γ := by
  have b := shape_over (splitClock s) u
  have d := shape_over (splitClock t) v
  have k := native_tables (splitClock s) (splitClock t) a r q
    (quotient_characters L (splitClock s) h m) (quotient_characters M (splitClock t) h n)
  exact test_isogeny (splitClock s) (splitClock t) (native_complete a r) (native_complete a q)
    b d (shape_dense s) (shape_dense t) k (original_types L (splitClock s) (shape_weil u) h b m)
    (original_hilbert L (splitClock s) h b m)

end Reduction
end ReturnComparison.Gaussian
