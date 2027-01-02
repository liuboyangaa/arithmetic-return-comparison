import Gaussian.CyclicNative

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
variable [(defect φ).Normal] [(defect ψ).Normal] {e f : L.Z ⧸ defect φ ≃ₜ* M.Z ⧸ defect ψ}

def LiftAt (φ : L.Z →ₜ* W.W) (ψ : M.Z →ₜ* W.W) [(defect φ).Normal] [(defect ψ).Normal]
    (e : L.Z ⧸ defect φ ≃ₜ* M.Z ⧸ defect ψ) (x : L.Z) (y : M.Z) : Prop :=
  ψ y = φ x ∧ Paired φ ψ e x y ∧ LabelsAt L M x y

theorem lifts (a : Foundations ℚ) (r : FiniteLaws L ℚ) (q : FiniteLaws M ℚ)
    (u : Shape.Shape L) (v : Shape.Shape M)
    (h : W.IsWeil) (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ) :
    ∃ e, Full φ ψ e ∧ Families L M (LiftAt φ ψ e) := by
  obtain ⟨s⟩ := u.split
  obtain ⟨t⟩ := v.split
  obtain ⟨e,c,R,k,j,b,p⟩ := first_family s t a r q u v h m n
  refine ⟨e,c,b,fun σ => ?_⟩
  obtain ⟨w,z,l⟩ := p σ
  refine ⟨w,fun x => ?_,l⟩
  obtain ⟨d,g,f,r'⟩ := z x
  exact ⟨d,g,f,all_values s t a r q h m n k j _ _ r'⟩

theorem conjugate_lift (n : W.IsQuotient M ψ)
    {z : M.Z} (p : ψ z = 1) (w : ∀ u, f u = projectDefect ψ z * e u * (projectDefect ψ z)⁻¹)
    {x : L.Z} {y : M.Z} (b : LiftAt φ ψ e x y) : LiftAt φ ψ f x (z*y*z⁻¹) := by
  have t : M.gal z = 1 := ((original_link M n).gal _).symm.trans (by rw [p,map_one])
  refine ⟨?_,?_,fun E _ _ a r q i P => ?_⟩
  · rw [map_mul,map_mul,map_inv,p,one_mul,inv_one,mul_one,b.1]
  · unfold Paired
    rw [w,show e (projectDefect φ x) = projectDefect ψ y from b.2.1,map_mul,map_mul,map_inv]
  · rw [inner_character (q.bijection i) t,b.2.2 E a r q]

end Reduction
end ReturnComparison.Gaussian
