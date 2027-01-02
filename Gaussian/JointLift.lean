import Gaussian.JointProjection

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


theorem exact_lift (a : Foundations ℚ) (r : FiniteLaws L ℚ) (q : FiniteLaws M ℚ)
    (u : Shape.Shape L) (v : Shape.Shape M)
    (h : W.IsWeil) (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ)
    (k : AllAt φ ψ (L.χ baseQ) (M.χ baseQ) F) :
    ∃ w : factor s ≃ₜ* factor t,
      CentralKernel.Preserves (splitClock s).frobenius (splitClock t).frobenius
        (splitClock s).γ (splitClock t).γ w ∧
      ∀ z, (splitClock s).lift (splitClock t) w z = F z := by
  let S := splitClock s
  let T := splitClock t
  have z := native_tables S T a r q
    (quotient_characters L S h m) (quotient_characters M T h n)
  have i := native_complete a r
  have j := native_complete a q
  have y : Alike S.frobenius T.frobenius :=
    ⟨test_gives S T i j (shape_dense s) z.le,test_gives T S j i (shape_dense t) z.ge⟩
  have b (x : factor s) : compactPart S (sec S x) = x := congrArg Prod.snd (sec_val S x)
  obtain ⟨w,p,c⟩ := recognises (A := factor s) (B := factor t) y
    (shape_over S u) (shape_over T v) (test_galois S T i j)
    (compactPart S).toMonoidHom (sec S).toMonoidHom b (compactPart T ∘ F)
    (compact_over s t m n k.1) (compact_exact s t a r q k.2)
  refine ⟨w,p,fun x => T.f.injective ?_⟩
  exact (S.lifted T w x).trans (Prod.ext (clock_at s t h m n k.1 x) (c x).symm)

end WeilDescent.Native
end ReturnComparison.Gaussian
