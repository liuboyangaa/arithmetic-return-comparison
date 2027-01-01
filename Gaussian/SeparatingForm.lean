import Gaussian.Similar

/-! Make the separating rank-one form into a single summand in the
original automorphic interface. -/
noncomputable section
namespace ReturnComparison.Gaussian
open NumberField Filter Matrix RamanujanSelberg LocalLanglandsTheory
open GaussianFoundations.Motives.Arithmetic (exists_smul_prime liesOver)
open scoped Pointwise Topology ComplexConjugate
open Spectrum
namespace Parameters

variable {D D' : Datum} {K : Type} [Field K] [NumberField K] {ε : K →+* Qb}
  {v : Pl K} {p : Nat.Primes} {x : D.Z} {σ : GQ} {i : ℤ} {c : SU2}
  {n m : ℕ}

  {ρ : D'.Z → Mat n} {Y : RealIsobaricSum K} {a : Multiset ℂ}

def singleForm (f : Form K) : RealIsobaricSum K := ⟨1,fun _ => f,fun _ => 0⟩

theorem sep_form (h : D.Laws ε) :
    ∃ (W : RealIsobaricSum K) (z : (K →+* ℂ) → ℂ), Function.Injective z ∧
      W.Unitary ∧ (∀ᶠ v in cofinite, ∃ a, W.HasIsobaricSatakeParameters v a) ∧
      ∀ τ, W.HasIsobaricInfinitesimalCharacter τ {z τ} := by
  obtain ⟨f,z,_,e,i,m⟩ := h.sep
  refine ⟨singleForm f,z,i,fun _ => rfl,?_,?_⟩
  · filter_upwards [e] with v hv
    obtain ⟨b,c⟩ := hv
    exact ⟨_,fun _ => b,fun _ => c,rfl⟩
  · intro τ
    refine ⟨fun _ => {z τ},fun _ => m τ,?_⟩
    change {z τ} = ∑ _ : Fin 1, ({z τ} : Multiset ℂ).map (fun u => u + ((0 : ℝ) : ℂ))
    simp

end Parameters

end ReturnComparison.Gaussian
