import Gaussian.JointRecognises
import Gaussian.JointLimit
import Gaussian.TraceGap
import Gaussian.NativeClock

noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent.Native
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

open MixedMoments
open GeneralLinearForms.Unique (IsUnitaryRepCharacter Alike)

open JointDiagrams
variable {F : L.Z → M.Z}


theorem compact_exact (a : Foundations ℚ) (r : FiniteLaws L ℚ) (q : FiniteLaws M ℚ)
    (k : Exact (L.χ baseQ) (M.χ baseQ) F) :
    Exact (fun j : Probe (A := factor s) (B := factor t)
      (splitClock s).frobenius (splitClock t).frobenius =>
        j.left ∘ compactPart (splitClock s)) Probe.right (compactPart (splitClock t) ∘ F) := by
  intro j x y z
  obtain ⟨P,b,c⟩ := from_rational s t a r q j
  have u := (b (x*y*z⁻¹)).trans ((k P x y z).trans (c _).symm)
  rw [map_mul t.f,map_mul t.f,map_inv t.f] at u
  exact u

theorem compact_over (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ)
    (l : ∀ z, ψ (F z) = φ z) (x : L.Z) :
    (splitClock s).γ (compactPart (splitClock s) x) =
      (splitClock t).γ (compactPart (splitClock t) (F x)) := by
  have b := (original_link L m).gal x
  have d := (original_link M n).gal (F x)
  rw [l] at d
  exact ((splitClock s).gal x).trans (b.symm.trans (d.trans ((splitClock t).gal (F x)).symm))

theorem clock_at (h : W.IsWeil) (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ)
    (l : ∀ z, ψ (F z) = φ z) (x : L.Z) : (s.f x).1 = (t.f (F x)).1 := by
  apply Multiplicative.toAdd.injective
  rw [original_weight t h n,original_weight s h m,l]

end WeilDescent.Native
end ReturnComparison.Gaussian
