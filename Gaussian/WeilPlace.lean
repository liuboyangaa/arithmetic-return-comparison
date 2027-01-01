import Gaussian.GeometricRamification
import GaussianModel.QuaternionForms.WeilGroup.Main

/-! The classical local field of the arithmetic quotient. The place
has to be the one detected before making any local-field choices. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory Filter Topology Set
open GaussianFoundations
open GaussianFoundations.Motives.Conductors (Setting)
open QuaternionForms.Cone
open scoped ENNReal

variable {Z : Flow} {γ : Z →ₜ* GalQ} {κ : Measure Z}
  {D : Spot → Subgroup Z} {μ : Spot → Measure Z}
  {S : Zeros.Spectrum Z} {E : Zeros.Energy Z}
  {p : Nat.Primes} {j : ℕ} {v : AlgebraicPrime}

open QuaternionForms QuaternionForms.Translations GaussianFoundations.Laurent

variable {L : Type} [CField L] {α : Translations L Z} {o : α.Place}

open GaussianFoundations.Integers
open GaussianFoundations.Motives.GaloisCurveConstruction
open GaussianFoundations.Motives (Onto)

variable {Λ : Lin} [World Λ] [Integers.Large Λ] {Θ : Theta Λ} {N : Cover Θ Z}
  {φ : OpsIn L Λ}
  {Y : Flow} {K : Type} [CField K] {β : Translations K Y} {ψ : OpsIn K Λ}
  {M : Cover Θ Y} {q : Onto Z Y} {i : K →ₒ L}

variable {x : α.Place} {y : β.Place} {spot : Spot}

variable {A : y.Completion} {B : x.Completion}

open QuaternionForms.Weil QuaternionForms.Weil.Numbers
variable [Fact (p : ℕ).Prime] {ι : Qbar →ₐ[ℚ] PadicAlgCl p}

def padicMark (ι : Qbar →ₐ[ℚ] PadicAlgCl p) : AlgebraicPrime :=
  let f := (algebraMap (PadicAlgCl p) ℂ_[p]).comp ι.toRingHom
  ⟨p,(NormedField.toAbsoluteValue _).comp f.injective,
    .inr ⟨inferInstance,f,fun _ => rfl⟩⟩

theorem padic_abs (ι : Qbar →ₐ[ℚ] PadicAlgCl p) (z : Qbar) :
    (padicMark ι).abs z = ‖ι z‖ := PadicComplex.norm_extends p (ι z)

theorem fixed_res (ι : Qbar →ₐ[ℚ] PadicAlgCl p) (w : WeilGroup p) :
    res ι w • padicMark ι = padicMark ι := by
  refine AlgebraicPrime.ext ?_ ?_
  · rfl
  ext z
  rw [AlgebraicPrime.smul_abs,padic_abs,padic_abs]
  change ‖ι (((res ι w)⁻¹) z)‖ = ‖ι z‖
  rw [← map_inv,res_apply]
  exact (WeilGroup.gal w⁻¹).norm_apply _

theorem detects_padic (h : Carries γ x.D p v) (l : x.D → WeilGroup p)
    (e : ∀ σ : x.D, γ σ = res ι (l σ)) : padicMark ι = v := by
  symm
  apply detects_mark h
  intro z n
  rw [show γ z = _ from e ⟨z,n⟩]
  exact fixed_res _ _

theorem usual_place (A : Cone.Arithmetic α κ) (data : Setting E κ S γ)
    (sur : BijOn γ {z | Z.pos z = 0} univ)
    (h : x.IsOver p) (B : x.Completion) :
    ∃ (ι : Qbar →ₐ[ℚ] PadicAlgCl p) (w : x.D ≃ₜ* WeilGroup p),
      Usual B.disc w ∧ ∀ σ : x.D, γ σ = res ι (w σ) := by
  obtain ⟨D,μ,s,e,m⟩ := A.exists_splits h B
  have j : ∃ j : x.D ≃ₜ* D p, ∀ σ, (j σ).val = σ.val := by
    rw [e]
    exact ⟨.refl _,fun _ => rfl⟩
  obtain ⟨j,r⟩ := j
  have a : IsTower γ D μ := ⟨sur,_,_,_,data,s⟩
  obtain ⟨ι,w,k,l⟩ := a.exists_usual B.disc j (fun σ => congrArg Z.pos (r σ))
    (by simp only [r]; exact m)
  exact ⟨ι,w,k,fun σ => (congrArg γ (r σ)).symm.trans (l σ)⟩

end ReturnComparison.Gaussian
