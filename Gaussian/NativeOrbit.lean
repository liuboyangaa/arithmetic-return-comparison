import Gaussian.NativeCompatible

/-! Extension from a single field. The original centered character
test implies preservation of all available labels on every field. -/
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

def CorrectAt (t : Shape.Splitting M) (φ : L.Z →ₜ* W.W) (ψ : M.Z →ₜ* W.W)
    (a : fieldGroup (original L).datum i ≃ₜ* fieldGroup (original M).datum i) : Prop :=
  (∀ z, ψ (a z).val = φ z.val) ∧
  ∀ P, Centered t i P → ∀ z, M.χ i P (a z).val = L.χ i P z.val

theorem correct_orbit (v : Shape.Shape M) (h : W.IsWeil) (n : W.IsQuotient M ψ)
    (j : CentralKernel.Separated (Der (factor t)))
    (u : Unramified K) (p : FiniteLaws L K) (q : FiniteLaws M K)
    (c : Compatible s t φ ψ e) :
    CorrectAt t φ ψ a ↔ ∃ y : M.Z, ψ y = 1 ∧
      ∀ z, (a z).val = y * e z.val * y⁻¹ := by
  constructor
  · rintro ⟨b,w⟩
    let r := restrictTo (D := (original L).datum) (D' := (original M).datum) e c.gal i
    exact centered_inner t (a := r) (b := a) (q.bijection i) v h n j
      (fun _ => c.overW _) b (fun P k z => (c.labels K u p q i P z.val).trans (w P k z).symm)
  · rintro ⟨y,b,w⟩
    have d : M.gal y = 1 := ((original_link M n).gal y).symm.trans (by rw [b,map_one])
    constructor
    · intro z
      have l (x : L.Z) : ψ (y * e x * y⁻¹) = φ x := by
        rw [map_mul,map_mul,map_inv,b,one_mul,inv_one,mul_one,c.overW]
      exact (congrArg ψ (w z)).trans (l z.val)
    · intro P _ z
      exact (congrArg (M.χ i P) (w z)).trans ((inner_character (q.bijection i) d _ _).trans
        (c.labels K u p q i P z.val))

theorem extend_centered (q₀ : FiniteLaws M ℚ) (v : Shape.Shape M)
    (h : W.IsWeil) (n : W.IsQuotient M ψ) (j : CentralKernel.Separated (Der (factor t)))
    (u : Unramified K) (p : FiniteLaws L K) (q : FiniteLaws M K)
    (c : Compatible s t φ ψ e) :
    CorrectAt t φ ψ a ↔ ∃ f, Compatible s t φ ψ f ∧ ∀ z, (a z).val = f z.val := by
  constructor
  · intro r
    obtain ⟨y,b,w⟩ := (correct_orbit s t v h n j u p q c).mp r
    let g := translate (D := (original L).datum) (D' := (original M).datum) e y
    have g' (x : L.Z) : g x = y * e x * y⁻¹ :=
      translate_apply (D := (original L).datum) (D' := (original M).datum) e y x
    exact ⟨g,inner_compatible s t q₀ n c b g',fun z => (w z).trans (g' z.val).symm⟩
  · rintro ⟨f,b,w⟩
    exact ⟨fun z => (congrArg ψ (w z)).trans (b.overW z.val),
      fun P _ z => (congrArg (M.χ i P) (w z)).trans (b.labels K u p q i P z.val)⟩

end WeilDescent.Native
end ReturnComparison.Gaussian
