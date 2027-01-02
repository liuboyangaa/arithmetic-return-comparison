import Gaussian.NativeOrbit

/-! One centered test family at the rational level characterizes the
whole space of comparisons, even for independently chosen splittings. -/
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

variable {e f : L.Z ≃ₜ* M.Z}
    {a : fieldGroup (original L).datum i ≃ₜ* fieldGroup (original M).datum i}

def Rational (t : Shape.Splitting M) (φ : L.Z →ₜ* W.W) (ψ : M.Z →ₜ* W.W)
    (f : L.Z ≃ₜ* M.Z) : Prop :=
  (∀ z, ψ (f z) = φ z) ∧
  ∀ P, Centered t baseQ P → ∀ z, M.χ baseQ P (f z) = L.χ baseQ P z

theorem rational_orbit (v : Shape.Shape M) (h : W.IsWeil)
    (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ)
    (j : CentralKernel.Separated (Der (factor t))) (q : FiniteLaws M ℚ)
    (c : Compatible s t φ ψ e) :
    Rational t φ ψ f ↔ ∃ y : M.Z, ψ y = 1 ∧ ∀ z, f z = y * e z * y⁻¹ := by
  constructor
  · rintro ⟨b,w⟩
    have g (x : L.Z) : M.gal (f x) = L.gal x :=
      ((original_link M n).gal (f x)).symm.trans
        ((congrArg W.gal (b x)).trans ((original_link L m).gal x))
    let r := restrictTo (D := (original L).datum) (D' := (original M).datum) e c.gal baseQ
    let u := restrictTo (D := (original L).datum) (D' := (original M).datum) f g baseQ
    obtain ⟨y,l,d⟩ := centered_inner t (a := r) (b := u) (q.bijection baseQ) v h n j
      (fun z => c.overW z.val) (fun z => b z.val)
      (fun P k z => (c.rational P z.val).trans (w P k z.val).symm)
    exact ⟨y,l,fun x => d ⟨x,base_mem _ _⟩⟩
  · rintro ⟨y,l,d⟩
    have k := inner_compatible s t q n c l d
    exact ⟨k.overW,fun P _ => k.rational P⟩

theorem rational_iff (v : Shape.Shape M) (h : W.IsWeil)
    (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ)
    (j : CentralKernel.Separated (Der (factor t))) (q : FiniteLaws M ℚ)
    (c : Compatible s t φ ψ e) :
    Rational t φ ψ f ↔ Compatible s t φ ψ f := by
  constructor
  · intro p
    obtain ⟨y,l,d⟩ := (rational_orbit s t v h m n j q c).mp p
    exact inner_compatible s t q n c l d
  · exact fun k => ⟨k.overW,fun P _ => k.rational P⟩

end WeilDescent.Native
end ReturnComparison.Gaussian
