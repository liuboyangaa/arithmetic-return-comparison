import Gaussian.Presentations
import GaussianModel.QuaternionForms.Cone.ExplicitFormula.GammaFactors
import GaussianModel.QuaternionForms.Cone.ExplicitFormula.LocalTerms

/-! Extract the archimedean rather than the atomic conclusion of
functional-equation rigidity. After matching all Euler terms there is
no Dirichlet series in the remaining transform. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory Filter Topology Set
open GaussianFoundations GaussianFoundations.Zeros GaussianFoundations.Zeros.LFun
open GaussianFoundations.Motives.Conductors QuaternionForms.Cone
open Complex
open scoped ENNReal

variable {a b : ℝ → ℂ} {d : ℝ} {Λ Ξ : ℂ → ℂ} {r r' : ℕ}

theorem arch_detect (m : Measurable a) (bd : ∀ ξ, ‖a ξ‖ ≤ d)
    (flat : ∀ s : ℂ, s.re = 1 / 2 → (arch k2 a s).im = 0) :
    ∀ᵐ ξ ∂volume.restrict (Ioi (0 : ℝ)), a ξ = 0 := by
  let w := (Ioi (0 : ℝ)).indicator fun ξ => a ξ * k2 (1/2) ξ
  have int : Integrable w := (integrable_indicator_iff measurableSet_Ioi).mpr
    (dom_k2.integrable_mul m bd (by simp))
  have z (ξ : ℝ) (p : ξ ≤ 0) : w ξ = 0 := indicator_of_notMem (not_lt.mpr p) _
  have eq (s : ℂ) (e : s.re = 0) :
      (∫ ξ, w ξ * exp (s * ξ)).im = 0 := by
    rw [show (fun ξ : ℝ => w ξ * exp (s * ξ)) =
      (Ioi (0 : ℝ)).indicator (fun ξ => a ξ * k2 (1/2 - s) ξ) from ?_,
      integral_indicator measurableSet_Ioi]
    · exact flat _ (by simp [e])
    funext ξ
    by_cases p : ξ ∈ Ioi (0 : ℝ)
    · simp only [w,indicator_of_mem p,k2]
      rw [show -(1/2 - s) * (ξ : ℂ) = -(1/2 : ℂ) * ξ + s * ξ by ring, exp_add]
      ring
    simp [w,p]
  filter_upwards [ae_restrict_of_ae (ae_zero_of_real int z eq),
    ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with ξ h p
  have pos : 0 < ξ := p
  have nz : (1 - exp (-2 * (ξ:ℂ))) ≠ 0 := by
    exact sub_ne_zero.mpr (fun e => (Real.exp_lt_one_iff.mpr (show -2 * ξ < 0 by linarith)).ne
      (ofReal_injective (by simpa using e.symm)))
  have k := h pos
  rw [show w ξ = _ from indicator_of_mem p (fun u => a u * k2 (1/2) u)] at k
  exact (mul_eq_zero.mp k).resolve_right
    (div_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr pos.ne') (exp_ne_zero _)) nz)

theorem arch_compare {c : ℝ → ℂ} (h : Completes a r Λ) (k : Completes c r' Ξ)
    (m : Measurable b) (bd : ∀ ξ, ‖b ξ‖ ≤ d) {A B : ℂ}
    (local_eq : ∀ s : ℂ, 1 < s.re →
      Ξ s = (s * (s - 1)) ^ r' *
        exp (LSeries (logCoeff a) s + arch k0 b s + B * s + A)) :
    ∀ᵐ ξ ∂volume.restrict (Ioi (0 : ℝ)), a ξ = b ξ := by
  obtain ⟨D,ha⟩ := h.bound
  obtain ⟨B₀,A₀,e⟩ := h.eq
  have me := h.measurable.sub m
  have norm (ξ : ℝ) : ‖(a - b) ξ‖ ≤ D + d := norm_sub_le_of_le (ha ξ) (bd ξ)
  let G := fun s => arch k0 (a-b) s + (B₀-B) * s + (A₀-A)
  have der (s : ℂ) (p : 0 < s.re) : HasDerivAt G (arch k1 (a-b) s + (B₀-B)) s :=
    ((hasDerivAt_archimedean_k0 me norm p).fun_add (hasDerivAt_const_mul _)).add_const _
  have der' (s : ℂ) (p : 0 < s.re) :=
    (hasDerivAt_archimedean_k1 me norm p).add_const (B₀-B)
  have diff : DifferentiableOn ℂ G {s | 0 < s.re} :=
    fun s p => (der s p).differentiableAt.differentiableWithinAt
  have eq (s : ℂ) (p : 0 < s.re) : Λ s = Ξ s * exp (G s) := by
    apply h.eq_mul k diff _ p
    intro z q
    have q' := one_pos.trans q
    have sub : arch k0 (a-b) z = arch k0 a z - arch k0 b z := by
      simp only [arch,Pi.sub_apply,sub_mul,
        integral_sub (dom_k0.integrable_mul h.measurable ha q') (dom_k0.integrable_mul m bd q')]
    rw [e _ q,local_eq _ q,mul_assoc _ (exp _),← exp_add]
    simp only [G,sub,logLocalFactorProduct]
    ring_nf
  obtain ⟨_,arg⟩ := h.const_arg k diff.continuousOn eq
  exact (arch_detect me norm fun s l => (of_const_arg der der' arg l).2).mono
    fun _ z => sub_eq_zero.mp z

end ReturnComparison.Gaussian
