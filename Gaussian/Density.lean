import Gaussian.Pole

/-! Equality of characters can be tested on the large-prime crossing
measures of a single flow. Testing all positive powers is essential
in the use of the pole argument below. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory ComplexConjugate Filter MeasureTheory
open GaussianFoundations GaussianFoundations.Zeros
open GaussianFoundations.Motives.Conductors (Setting completes_product exists_terms vonMangoldt_pow)
open ArithmeticFunction (vonMangoldt)

variable {Z : Flow} {E : Energy Z} {κ : Measure Z} {S : Spectrum Z} {γ : Z →ₜ* GalQ}

/-- A finite set of exceptional rational primes cannot change the mean. -/
theorem crossing_mean [Riemann] (data : Setting E κ S γ) (σ τ : URep Z)
    (h : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j > 0,
      ∫ z, σ.char z ∂atDegree κ p j = ∫ z, τ.char z ∂atDegree κ p j) :
    (∫ u, σ.char u ∂Zeros.haar Z) = ∫ u, τ.char u ∂Zeros.haar Z := by
  obtain ⟨ι, inst, χ, irr, sum⟩ := σ.char_eq_sum
  obtain ⟨a, n, ob, _, ts⟩ := exists_terms data.crosses data.gives data.integral σ
    (fun i => ⟨_, irr i, rfl⟩) sum
  obtain ⟨ι', inst', χ', irr', sum'⟩ := τ.char_eq_sum
  obtain ⟨b, m, ob', _, tt⟩ := exists_terms data.crosses data.gives data.integral τ
    (fun i => ⟨_, irr' i, rfl⟩) sum'
  rw [σ.integral_char] at ob ⊢
  rw [τ.integral_char] at ob' ⊢
  have eq := pole_order (completes_product ob.formula) (completes_product ob'.formula) (by
    filter_upwards [h] with p hp prime j pos
    exact mul_left_cancel₀ (show (vonMangoldt (p ^ j) : ℂ) ≠ 0 by
      rw [vonMangoldt_pow prime pos]
      exact_mod_cast prime.log_pos.ne') ((ts p prime j pos).symm.trans
        ((hp prime j pos).trans (tt p prime j pos))))
  rw [eq]

/-- Multiplying by arbitrary test characters upgrades equality on the
large-prime supports to equality on the entire flow. -/
theorem crossing_characters [Riemann] (data : Setting E κ S γ) (σ τ : URep Z)
    (h : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j > 0,
      ∀ᵐ z ∂atDegree κ p j, σ.char z = τ.char z) : σ.char = τ.char := by
  have pair (ρ : URep Z) :
      (∫ u, σ.char u * conj (ρ.char u) ∂Zeros.haar Z) =
        ∫ u, τ.char u * conj (ρ.char u) ∂Zeros.haar Z := by
    have eq := crossing_mean data (σ.prod ρ.bar) (τ.prod ρ.bar) (by
      filter_upwards [h] with p hp prime j pos
      apply integral_congr_ae
      filter_upwards [hp prime j pos] with z hz
      simp only [URep.prod_char, Pi.mul_apply, hz])
    simpa only [URep.prod_char, URep.bar_char, Pi.mul_apply, Pi.star_apply,
      Complex.star_def] using eq
  let d (u : Z.ker) := σ.char u - τ.char u
  have ct : Continuous d := by unfold d; fun_prop
  have int (ρ η : URep Z) :
      Integrable (fun u : Z.ker => ρ.char u * conj (η.char u)) (Zeros.haar Z) :=
    integrable_haar (by fun_prop)
  have zero (ρ : URep Z) : ∫ u, d u * conj (ρ.char u) ∂Zeros.haar Z = 0 := by
    simp only [d, sub_mul]
    rw [integral_sub (int σ ρ) (int τ ρ), pair, sub_self]
  have nc : Continuous (fun u => ‖d u‖ ^ 2) := ct.norm.pow 2
  have van : ∫ u, ‖d u‖ ^ 2 ∂Zeros.haar Z = 0 := by
    rw [← Complex.ofReal_inj, ← integral_complex_ofReal, Complex.ofReal_zero]
    simp only [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    have e (u : Z.ker) : conj (d u) = conj (σ.char u) - conj (τ.char u) := map_sub ..
    simp only [e, mul_sub]
    rw [integral_sub (integrable_haar (by fun_prop)) (integrable_haar (by fun_prop)),
      zero, zero, sub_zero]
  have everywhere := Measure.eq_of_ae_eq
    ((integral_eq_zero_iff_of_nonneg (fun u => sq_nonneg _) (integrable_haar nc)).mp van)
    nc continuous_const
  funext z
  have k := congrFun everywhere (toKer Z z)
  simpa [d, coe_toKer, sub_eq_zero] using k


end ReturnComparison.Gaussian
