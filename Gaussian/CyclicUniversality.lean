import Gaussian.CyclicLifts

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

def conjugate {A B : Type} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
    [IsTopologicalGroup B] (z : B) (w : A ≃ₜ* B) : A ≃ₜ* B :=
  w.trans (adjust (ContinuousMulEquiv.refl B) z)

theorem conjugate_family (n : W.IsQuotient M ψ)
    {z : M.Z} (p : ψ z = 1) (w : ∀ u, f u = projectDefect ψ z * e u * (projectDefect ψ z)⁻¹)
    (c : Families L M (LiftAt φ ψ e)) : Families L M (LiftAt φ ψ f) := by
  have t : M.gal z = 1 := ((original_link M n).gal _).symm.trans (by rw [p,map_one])
  obtain ⟨b,g⟩ := c
  refine ⟨conjugate (⟨z,t⟩ : componentMapKernel M.gal) b,fun σ => ?_⟩
  obtain ⟨d,a,k⟩ := g σ
  let U := cyclic (Γ := { G := GalQ }) σ
  let y : pre M.gal U := ⟨z,show M.gal z ∈ U by rw [t];exact U.one_mem⟩
  refine ⟨conjugate y d,fun x => ⟨?_,conjugate_lift n p w (a x).2⟩,fun x u l => ?_⟩
  · change _ = M.gal (z * (d x).val * z⁻¹)
    rw [map_mul,map_mul,map_inv,t,one_mul,inv_one,mul_one,(a x).1]
  · exact congrArg (fun m => z * m * z⁻¹) (k x u l)

theorem lift_each (a : Foundations ℚ) (r : FiniteLaws L ℚ) (q : FiniteLaws M ℚ)
    (u : Shape.Shape L) (v : Shape.Shape M)
    (h : W.IsWeil) (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ)
    (b : Checked φ ψ f) : Families L M (LiftAt φ ψ f) := by
  obtain ⟨e,c,d⟩ := lifts a r q u v h m n
  obtain ⟨z,l,p⟩ := one_orbit v h n q (screen a r q c) b
  exact conjugate_family n l p d

end Reduction
end ReturnComparison.Gaussian
