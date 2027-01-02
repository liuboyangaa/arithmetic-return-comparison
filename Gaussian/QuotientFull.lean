import Gaussian.QuotientTests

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
    {L M : Langlands} {A B : Cpt} {p : Nat.Primes} {d m : ℕ}
    {P : Isobaric K} {x : L.Z} {σ : GQ}


open GeneralLinearForms.Unique (St_weil)
open GeneralLinearForms.MainStatements₂.LanglandsGroupUniqueness (TateLifts IsModel)
variable (s : Shape.Splitting L) (t : Shape.Splitting M)
    {φ : L.Z →ₜ* W.W} {ψ : M.Z →ₜ* W.W}


open GeneralLinearForms.Unique (componentMapKernel Over)
open OpenGroups
variable (v : Shape.Shape M) (h : W.IsWeil) (n : W.IsQuotient M ψ)
variable [(defect ψ).Normal]
variable [(defect φ).Normal] {e f : L.Z ⧸ defect φ ≃ₜ* M.Z ⧸ defect ψ}

include n in
theorem conjugate_full (c : Full φ ψ e) {y : M.Z} (l : ψ y = 1)
    (k : ∀ z, f z = projectDefect ψ y * e z * (projectDefect ψ y)⁻¹) :
    Full φ ψ f := by
  have p : toWeil ψ (projectDefect ψ y) = 1 := l
  have b : M.gal y⁻¹ = 1 :=
    ((original_link M n).gal _).symm.trans (by rw [map_inv,l,inv_one,map_one])
  refine ⟨fun z => ?_,fun E _ _ a r q i P => ?_⟩
  · rw [k,map_mul,map_mul,map_inv,p,one_mul,inv_one,mul_one,c.1]
  · have d := c.2 E a r q i P
    refine ⟨d.1,fun w => (detects_both w).1,fun u x z j => ?_⟩
    refine (d.2.mpr u x (y⁻¹ * z * (y⁻¹)⁻¹) ?_).trans (inner_character (q.bijection i) b z P)
    unfold Paired at j ⊢
    simp only [map_mul,map_inv]
    rw [← j,k]
    simp [mul_assoc]

include v h n in
theorem test_iff (a : Foundations ℚ) (r : FiniteLaws L ℚ) (q : FiniteLaws M ℚ)
    (u : Shape.Shape L) (m : W.IsQuotient L φ) :
    Checked φ ψ f ↔ Full φ ψ f := by
  refine ⟨fun b => ?_,screen a r q⟩
  obtain ⟨s⟩ := u.split
  obtain ⟨t⟩ := v.split
  obtain ⟨_,_,e,d,_,_,g⟩ := compare s t a r q u v h m n
  have j : Full φ ψ e := ⟨d,g⟩
  obtain ⟨y,l,k⟩ := one_orbit v h n q (screen a r q j) b
  exact conjugate_full n j l k

end Reduction
end ReturnComparison.Gaussian
