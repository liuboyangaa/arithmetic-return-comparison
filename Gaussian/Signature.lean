import Gaussian.AtomicTerms

/-! The signature of a number field now gives the continuous local
coefficient of the original Gaussian crossing measure. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory Filter Topology Set
open GaussianFoundations GaussianFoundations.Zeros GaussianFoundations.Zeros.LFun
open GaussianFoundations.Motives.Conductors QuaternionForms.Cone
open Complex
open scoped ENNReal

variable {a b : ℝ → ℂ} {d : ℝ} {Λ Ξ : ℂ → ℂ} {r r' : ℕ}

open GaussianFoundations.Statement GaussianFoundations.Zeros.Zeta
open ArithmeticFunction (vonMangoldt)
open NumberField

variable {Z : Flow} {γ : Z →ₜ* GalQ} {κ : Measure Z}
  {S : Zeros.Spectrum Z} {E : Zeros.Energy Z} {σ : Zeros.URep Z}
  {K : Type} [Field K] [NumberField K] {ψ : Hecke K} {f : GalQ → ℂ}

open InfinitePlace
open scoped Classical

def archWeight (ξ : ℝ) (n r : ℝ) : ℝ :=
  ((1 + Real.exp (-|ξ|)) * n + (1 - Real.exp (-|ξ|)) * r) / 2

theorem arch_pow {F : ℂ → ℂ} (h : Arch a F) (n : ℕ) : Arch (n • a) (F ^ n) := by
  induction n with
  | zero => simpa using Arch.one
  | succ n h' => simpa [add_smul,pow_succ] using h'.mul h

def signature (K : Type) [Field K] [NumberField K] (ξ : ℝ) : ℂ :=
  archWeight ξ (Module.finrank ℚ K) (nrRealPlaces K)

theorem signature_eq (K : Type) [Field K] [NumberField K] :
    signature K = nrRealPlaces K • decay 0 + nrComplexPlaces K • (decay 0 + decay 1) := by
  funext ξ
  simp [signature,archWeight,← card_add_two_mul_card_eq_rank K,decay,ofReal_exp]
  ring

theorem signature_arch (K : Type) [Field K] [NumberField K] :
    Arch (signature K) (1 : Hecke K).gamma := by
  let A := fun s : ℂ => Gammaℝ s
  let B := fun s : ℂ => Gammaℝ (s + 1)
  have ga : Arch (decay 0) A := by simpa [A] using Arch.gammaℝ (κ := 0) (by simp)
  have gb : Arch (decay 1) B := Arch.gammaℝ (κ := 1) (by simp)
  have e : (1 : Hecke K).gamma = A ^ nrRealPlaces K * (A * B) ^ nrComplexPlaces K := by
    funext s
    rw [Hecke.gamma,prod_eq_prod_mul_prod]
    have sh (v : InfinitePlace K) : (1 : Hecke K).shift v = 0 := by
      simp [Hecke.shift,Hecke.order]
    simp [Hecke.gammaAt,sh,mult_isReal,mult_isComplex,Finset.prod_range_succ,
      A,B,nrRealPlaces,nrComplexPlaces]
  rw [e,signature_eq]
  exact (arch_pow ga _).mul (arch_pow (ga.mul gb) _)

theorem signature_term [Riemann] (data : Setting E κ S γ)
    (F : IntermediateField ℚ Qbar) [NumberField F] :
    ∃ (ρ : URep Z) (a : ℝ → ℂ), IsTerms κ ρ a ∧
      (∀ z, ρ.char z = (fixedCount F.fixingSubgroup (γ z) : ℂ)) ∧
      a =ᵐ[volume.restrict (Ioi (0 : ℝ))] signature F := by
  obtain ⟨ρ,e⟩ := (reciprocal_field F).1.exists_unitaryRep_char_eq₂ γ
  have h : IsCrossing κ S := ⟨⟨_,data.crosses,data.gives⟩,data.integral⟩
  obtain ⟨a,t⟩ := h.exists_terms ρ
  refine ⟨ρ,a,t,fun z => ?_,arch_character data t (reciprocal_field F) e
    (Hecke.primitive_of_top _ rfl) Hecke.one_t (signature_arch F)⟩
  rw [e]
  exact (Complex.ofReal_natCast _).symm

end ReturnComparison.Gaussian
