import Gaussian.CyclicAdjust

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


open GeneralLinearForms.Unique (componentMapKernel pre Alike)
open GaussianFoundations.Motives (GalQ)
open OpenGroups CyclicLift
variable [(flat s).Normal] [(flat t).Normal]

def pieces (w : Native.factor s ⧸ flat s ≃ₜ* Native.factor t ⧸ flat t) : Prop :=
  Traced (Γ := { G := GalQ }) (G := Native.factor s) (H := Native.factor t)
    (splitClock s).frobenius (splitClock t).frobenius (splitClock s).γ (splitClock t).γ w

theorem native_pieces (a : Foundations ℚ) (r : FiniteLaws L ℚ) (q : FiniteLaws M ℚ)
    (u : Shape.Shape L) (v : Shape.Shape M)
    (h : W.IsWeil) (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ) :
    ∃ w, pieces s t w ∧ Adapted (splitClock s).frobenius (splitClock t).frobenius
      (splitClock s).γ (splitClock t).γ (flat s) (flat t) w := by
  let S := splitClock s
  let T := splitClock t
  have o := shape_over S u
  have p := shape_over T v
  have z := native_tables S T a r q
    (quotient_characters L S h m) (quotient_characters M T h n)
  have i := native_complete a r
  have j := native_complete a q
  have y : Alike S.frobenius T.frobenius :=
    ⟨test_gives S T i j (shape_dense s) z.le,test_gives T S j i (shape_dense t) z.ge⟩
  have k := same_theory _ (Native.factor s) (Native.factor t) { G := GalQ } _ _ _ _
    galQ_generic o p y (test_galois S T i j)
  obtain ⟨e,b,d⟩ := joint_adapted (G := Native.factor s) (H := Native.factor t) (Γ := { G := GalQ })
    k (original_types L S (shape_weil u) h o m) (original_hilbert L S h o m)
  exact ⟨e,on_cyclic (Γ := { G := GalQ }) o.1 b,d⟩

end Reduction
end ReturnComparison.Gaussian
