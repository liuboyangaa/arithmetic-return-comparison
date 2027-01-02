import Gaussian.JointRotations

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

open MixedMoments
open GeneralLinearForms.Unique (IsUnitaryRepCharacter Alike)

open JointDiagrams
variable {F : L.Z → M.Z}

open Set
variable {e f : L.Z ≃ₜ* M.Z}

def PlaceSamples (s : Shape.Splitting L) (t : Shape.Splitting M)
    (φ : L.Z →ₜ* W.W) (ψ : M.Z →ₜ* W.W) (i : Option Nat.Primes) : Prop :=
  ∀ d : Finset Args, ∃ f, Compatible s t φ ψ f ∧ ∃ z, ψ z = 1 ∧ ∀ j ∈ d,
    tag j = i → f (input L j) = z * input M j * z⁻¹

theorem at_one_place (v : Shape.Shape M) (h : W.IsWeil)
    (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ)
    (j : CentralKernel.Separated (Der (factor t))) (q : FiniteLaws M ℚ)
    (c : Compatible s t φ ψ e) (i : Option Nat.Primes)
    (k : PlaceSamples s t φ ψ i) :
    ∃ z, ψ z = 1 ∧ ∀ l, tag l = i → e (input L l) = z * input M l * z⁻¹ := by
  have : T2Space M.Z := M.separated
  let C (l : Args) := {z : M.Z | tag l = i → e (input L l) = z * input M l * z⁻¹}
  have d (l : Args) : IsClosed (C l) := by
    simp only [C,ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq continuous_const (by fun_prop)
  have p (w : Finset Args) : ({z | ψ z = 1} ∩ ⋂ l ∈ w, C l).Nonempty := by
    obtain ⟨f,b,z,r,a⟩ := k w
    obtain ⟨y,u,g⟩ := (rational_orbit s t v h m n j q c).mp
      (show Rational t φ ψ f from ⟨b.overW,fun P _ => b.rational P⟩)
    refine ⟨y⁻¹*z,show ψ (y⁻¹*z) = 1 by rw [map_mul,map_inv,r,u,inv_one,one_mul],
      mem_iInter.mpr fun l => mem_iInter.mpr fun l' o => ?_⟩
    have r := (g _).symm.trans (a l l' o)
    calc
      _ = y⁻¹ * (y * e (input L l) * y⁻¹) * y := by group
      _ = _ := by rw [r];group
  obtain ⟨z,r,l⟩ := (compact_fibres t n 1).inter_iInter_nonempty C d p
  exact ⟨z,r,fun i => mem_iInter.mp l i⟩

end WeilDescent.Native
end ReturnComparison.Gaussian
