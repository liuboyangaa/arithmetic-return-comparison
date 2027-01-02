import Gaussian.MixedPreserves
import Gaussian.NativeCompatible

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


def MixedFrobenius (s : Shape.Splitting L) (t : Shape.Splitting M) : Prop :=
  Spectra (A := factor s) (B := factor t) (splitClock s).frobenius (splitClock t).frobenius

theorem mixed_compact (a : Foundations ℚ) (r : FiniteLaws L ℚ) (q : FiniteLaws M ℚ)
    (u : Shape.Shape L) (v : Shape.Shape M)
    (h : W.IsWeil) (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ)
    (k : MixedFrobenius s t) :
    ∃ w : factor s ≃ₜ* factor t, CentralKernel.Preserves
      (splitClock s).frobenius (splitClock t).frobenius (splitClock s).γ (splitClock t).γ w := by
  let S := splitClock s
  let T := splitClock t
  have z := native_tables S T a r q
    (quotient_characters L S h m) (quotient_characters M T h n)
  have i := native_complete a r
  have j := native_complete a q
  have y : Alike S.frobenius T.frobenius :=
    ⟨test_gives S T i j (shape_dense s) z.le,test_gives T S j i (shape_dense t) z.ge⟩
  have : Nonempty Nat.Primes := ⟨⟨2,Nat.prime_two⟩⟩
  exact MixedMoments.preserves (A := factor s) (B := factor t) y
    (shape_over S u) (shape_over T v) (test_galois S T i j) k

end WeilDescent.Native
end ReturnComparison.Gaussian
