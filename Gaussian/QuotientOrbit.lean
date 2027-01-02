import Gaussian.QuotientInner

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

include t v h n in
theorem kernel_orbit {g : M.Z ⧸ defect ψ ≃ₜ* M.Z ⧸ defect ψ}
    (q : FiniteLaws M ℚ) (p : ∀ z, toWeil ψ (g z) = toWeil ψ z)
    (w : ∀ P, Descends ψ baseQ P → Reads ψ ψ g baseQ P) :
    ∃ y : M.Z, ψ y = 1 ∧ ∀ z, g z = projectDefect ψ y * z * (projectDefect ψ y)⁻¹ := by
  have := flat_normal t
  let R := reduced t v h n
  let θ := reducedWeil t v h n
  obtain ⟨ι,b⟩ := present t v h n
  let e := (ι.symm.trans g).trans ι
  have k (x) : e (ι x) = ι (g x) := by simp [e]
  have r (x) : θ (ι x) = toWeil ψ x := by
    obtain ⟨y,rfl⟩ := projects ψ x
    rw [b]
    exact factor_value (splitClock t) (flat t) (invisible t v h n) ψ (kills t v h n) y
  have l (x) : θ (e x) = θ x := by
    obtain ⟨z,rfl⟩ := ι.surjective x
    rw [k,r,r,p]
  have d (x) : R.datum.gal (e x) = R.datum.gal x :=
    (quotient_gal t v h n _).symm.trans ((congrArg W.gal (l x)).trans (quotient_gal t v h n x))
  let a := restrictTo (D := R.datum) (D' := R.datum) e d baseQ
  obtain ⟨y,j,m⟩ := quotient_inner t v h n (a := a) q (fun z => l z.val)
    (fun P u x z hz => w P u x.val z.val (ι.injective ((k _).symm.trans
      ((congrArg e (b x.val)).trans ((congrArg Subtype.val hz).trans (b z.val).symm)))))
  refine ⟨y,j,fun z => ι.injective ?_⟩
  rw [← k,map_mul,map_mul,map_inv,b]
  exact m ⟨ι z,base_mem _ _⟩

end Reduction
end ReturnComparison.Gaussian
