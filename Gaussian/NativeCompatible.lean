import Gaussian.NativeCentered

/-! Exact comparison and invariance under conjugation by the
Weil kernel, with all field labels read in the original notation. -/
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

structure Compatible (s : Shape.Splitting L) (t : Shape.Splitting M)
    (φ : L.Z →ₜ* W.W) (ψ : M.Z →ₜ* W.W) (e : L.Z ≃ₜ* M.Z) : Prop where
  overW : ∀ z, ψ (e z) = φ z
  gal : ∀ z, M.gal (e z) = L.gal z
  time : ∀ z, (t.f (e z)).1 = (s.f z).1
  rational : ∀ P : Isobaric ℚ, ∀ z, M.χ baseQ P (e z) = L.χ baseQ P z
  labels : AllNative L M e

theorem auxiliary_comparison (a : Foundations ℚ) (r : FiniteLaws L ℚ) (q : FiniteLaws M ℚ)
    (u : Shape.Shape L) (v : Shape.Shape M)
    (h : W.IsWeil) (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ) (y : Auxiliary) :
    ∃ e, Compatible s t φ ψ e := by
  obtain ⟨e,b,c,d,k,p⟩ := compare_finite s t a r q u v h m n ((auxiliary_iff t a q v h n).mp y)
  exact ⟨e,b,c,d,k,p⟩

theorem inner_character (k : M.Bijection i) {y : M.Z} (l : M.gal y = 1) (z : M.Z)
    (P : Isobaric K) : M.χ i P (y * z * y⁻¹) = M.χ i P z := by
  have b := k.move P y z
  rw [l] at b
  exact b

theorem inner_compatible (q : FiniteLaws M ℚ) (n : W.IsQuotient M ψ)
    (c : Compatible s t φ ψ e) {y : M.Z} (p : ψ y = 1)
    (b : ∀ z, f z = y * e z * y⁻¹) : Compatible s t φ ψ f := by
  have d : M.gal y = 1 := ((original_link M n).gal y).symm.trans (by rw [p,map_one])
  refine ⟨fun z => ?_,fun z => ?_,fun z => ?_,fun P z => ?_,fun E _ _ g r u i P z => ?_⟩
  · rw [b,map_mul,map_mul,map_inv,p,one_mul,inv_one,mul_one,c.overW]
  · rw [b,map_mul,map_mul,map_inv,d,one_mul,inv_one,mul_one,c.gal]
  · rw [b,map_mul,map_mul,map_inv,Prod.fst_mul,Prod.fst_mul,Prod.fst_inv,c.time]
    rw [mul_comm _ (t.f y).1⁻¹,← mul_assoc,inv_mul_cancel,one_mul]
  · rw [b,inner_character (q.bijection _) d,c.rational]
  · rw [b,inner_character (u.bijection _) d,c.labels E g r u]

end WeilDescent.Native
end ReturnComparison.Gaussian
