import Gaussian.NativeIntrinsic

/-! Transfer the separation property from one auxiliary curve.
Neither the Weil candidate nor its quotient map must be the one
used in the final comparison. -/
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

variable {V : Candidate} {π : L.Z →ₜ* V.W}

theorem native_exchange (a : Foundations ℚ) (r : FiniteLaws L ℚ) (q : FiniteLaws M ℚ)
    (u : Shape.Shape L) (v : Shape.Shape M)
    (b : V.IsWeil) (m : V.IsQuotient L π) (h : W.IsWeil) (n : W.IsQuotient M ψ) :
    CentralKernel.Separated (Der (factor s)) ↔ CentralKernel.Separated (Der (factor t)) := by
  have x := shape_over (splitClock s) u
  have y := shape_over (splitClock t) v
  have d := native_tables (splitClock s) (splitClock t) a r q
    (quotient_characters L (splitClock s) b m) (quotient_characters M (splitClock t) h n)
  have f := test_isogeny (splitClock s) (splitClock t) (native_complete a r) (native_complete a q)
    x y (shape_dense s) (shape_dense t) d (original_types L (splitClock s) (shape_weil u) b x m)
    (original_hilbert L (splitClock s) b x m)
  rw [CentralKernel.separation_iff,CentralKernel.separation_iff]
  exact f.1

def Auxiliary : Prop :=
  ∃ (N : Langlands) (V : Candidate) (π : N.Z →ₜ* V.W) (s : Shape.Splitting N),
    V.IsWeil ∧ V.IsQuotient N π ∧ FiniteLaws N ℚ ∧ Shape.Shape N ∧
    CentralKernel.Separated (Der (factor s))

theorem auxiliary_iff (a : Foundations ℚ) (q : FiniteLaws M ℚ) (v : Shape.Shape M)
    (h : W.IsWeil) (n : W.IsQuotient M ψ) :
    Auxiliary ↔ CentralKernel.Separated (Der (factor t)) := by
  constructor
  · rintro ⟨N,V,χ,s,b,m,r,u,j⟩
    exact (native_exchange s t a r q u v b m h n).mp j
  · exact fun j => ⟨M,W,ψ,t,h,n,q,v,j⟩

end WeilDescent.Native
end ReturnComparison.Gaussian
