import Gaussian.Support
import GaussianModel.Foundations.Motives.Conductors.Main

/-! The pole detected by the Gaussian explicit formula forces surjectivity
of the Galois projection. This argument uses neither a second tower nor a
surjectivity assumption on the candidate curve. -/
noncomputable section
namespace ReturnComparison.Gaussian
open Complex Filter Set MeasureTheory MulAction
open ShtukaTheory
open GaussianFoundations GaussianFoundations.Zeros
open GaussianFoundations.Motives.Conductors
open GaussianFoundations.Statement (Hecke)
open ArithmeticFunction (vonMangoldt)

theorem pole_order {a b : ℝ → ℂ} {r m : ℕ} {F G : ℂ → ℂ}
    (h : Completes a r F) (k : Completes b m G)
    (z : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j > 0,
      a (Real.log (p ^ j : ℕ)) = b (Real.log (p ^ j : ℕ))) : r = m := by
  obtain ⟨d, ha⟩ := h.bound
  obtain ⟨d', hb⟩ := k.bound
  obtain ⟨B, A, e⟩ := h.eq
  obtain ⟨B', A', e'⟩ := k.eq
  have ma : Measurable (a - b) := h.measurable.sub k.measurable
  have bd t : ‖(a - b) t‖ ≤ d + d' := norm_sub_le_of_le (ha t) (hb t)
  let D (s : ℂ) := logLocalFactorProduct (a - b) s + (B - B') * s + (A - A')
  have diff : DifferentiableOn ℂ D {s | 0 < s.re} := by
    intro s pos
    have ab := abscissa_small (s := s) bd (by simpa only [Pi.sub_apply, sub_eq_zero]) pos
    exact ((((LSeries_hasDerivAt ab).fun_add
      (LFun.hasDerivAt_archimedean_k0 ma bd pos)).fun_add
      (hasDerivAt_const_mul _)).add_const _).differentiableAt.differentiableWithinAt
  have cmp (s : ℂ) (above : 1 < s.re) :
      (s * (s-1)) ^ m * F s = (s * (s-1)) ^ r * (G s * exp (D s)) := by
    unfold D
    rw [e s above, e' s above,
      logLocalFactorProduct_sub h.measurable k.measurable ha hb above,
      mul_assoc _ (exp _), ← exp_add]
    ring_nf
  have same := h.eq_mul k diff cmp (s := 2) (by norm_num)
  have ne : F 2 ≠ 0 := by
    rw [e _ (by norm_num)]
    apply mul_ne_zero _ (exp_ne_zero _)
    exact pow_ne_zero _ (by norm_num)
  have H := cmp 2 (by norm_num)
  rw [← same] at H
  have eq : (2 : ℂ) ^ m = 2 ^ r := by
    convert mul_right_cancel₀ ne H using 2 <;> norm_num
  exact (Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) (by exact_mod_cast eq)).symm

variable {Z : Flow} {E : Energy Z} {κ : Measure Z} {S : Spectrum Z} {γ : Z →ₜ* GalQ}

theorem pole_mean [Riemann] (data : Setting E κ S γ)
    {K : Type} [Field K] [NumberField K] {ψ : Hecke K} {f : GalQ → ℂ}
    (r : Reciprocal f ψ) {m : ℕ} {Λ : ℂ → ℂ} (xi : ψ.IsXi m 0 Λ) :
    (∫ u, f (γ u) ∂Zeros.haar Z) = (m : ℂ) := by
  obtain ⟨π, val⟩ := r.1.exists_unitaryRep_char_eq₂ γ
  obtain ⟨ι, inst, χ, irr, sum⟩ := π.char_eq_sum
  obtain ⟨a, n, obeys, _, terms⟩ := exists_terms data.crosses data.gives data.integral π
    (fun i => ⟨_, irr i, rfl⟩) sum
  obtain ⟨b, compB, termsB⟩ := exists_completes xi
  have law := (data.compare r xi).1
  rw [π.integral_char] at obeys
  rw [val] at terms
  have eq := pole_order (completes_product obeys.formula) compB (by
    filter_upwards with p hp j pos
    have t := (terms p hp j pos).symm.trans ((law p hp j pos).trans (termsB _).symm)
    exact mul_left_cancel₀ (show (vonMangoldt (p ^ j) : ℂ) ≠ 0 by
      rw [vonMangoldt_pow hp pos]
      exact_mod_cast hp.log_pos.ne') t)
  rw [← eq, ← π.integral_char]
  simp only [val]

theorem average_fixed [Riemann] (data : Setting E κ S γ)
    (U : Subgroup GalQ) (op : IsOpen (U : Set GalQ)) :
    (∫ u, ((fixedBy (GalQ ⧸ U) (γ u)).ncard : ℝ) ∂Zeros.haar Z) ≤ 1 := by
  obtain ⟨F, _, rfl⟩ := exists_fixed op
  obtain ⟨m, ξ, xi⟩ := (1 : Hecke F).exists_xi_zero
    (Hecke.primitive_of_top _ rfl) (congrFun Hecke.one_t _)
  have bound := xi.le
  have e := pole_mean data (reciprocal_field F) xi
  have mean : (∫ u, ((fixedBy (GalQ ⧸ F.fixingSubgroup) (γ u)).ncard : ℝ) ∂Zeros.haar Z)
      = m := by
    rw [← Complex.ofReal_inj, ← integral_complex_ofReal]
    simpa only [Complex.ofReal_natCast] using! e
  rw [mean]
  exact_mod_cast bound

theorem open_supergroup [Riemann] (data : Setting E κ S γ)
    (U : Subgroup GalQ) (op : IsOpen (U : Set GalQ)) (le : ∀ u : Z.ker, γ u ∈ U) :
    U = ⊤ := by
  have := U.quotient_finite_of_isOpen op
  let t (u : Z.ker) : ℝ := (fixedBy (GalQ ⧸ U) (γ u)).ncard
  have c : Continuous t := (fixed_continuous _ op).comp
    (γ.continuous.comp continuous_subtype_val)
  have ge : (fun _ : Z.ker => (1 : ℝ)) ≤ᵐ[Zeros.haar Z] t := by
    apply Filter.Eventually.of_forall
    intro u
    have k : 0 < (fixedBy (GalQ ⧸ U) (γ u)).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨(1 : GalQ), QuotientGroup.eq.mpr
        (by simpa using U.inv_mem (le u))⟩
    change (1 : ℝ) ≤ ((fixedBy (GalQ ⧸ U) (γ u)).ncard : ℝ)
    exact_mod_cast (show 1 ≤ (fixedBy (GalQ ⧸ U) (γ u)).ncard from k)
  have same : (fun _ : Z.ker => (1 : ℝ)) =ᵐ[Zeros.haar Z] t := by
    have l := integrable_const (μ := Zeros.haar Z) (1 : ℝ)
    have r := integrable_haar c
    exact (integral_eq_iff_of_ae_le l r ge).mp
      ((integral_mono_ae l r ge).antisymm (by simpa [t] using average_fixed data U op))
  have identity := congrFun (Measure.eq_of_ae_eq same continuous_const c) 1
  apply Subgroup.index_eq_one.mp
  simpa [t, Subgroup.index, fixedBy] using identity.symm

/-- This already holds on the compact zero-time kernel. -/
theorem setting_onto [Riemann] (data : Setting E κ S γ) :
    Function.Surjective (fun u : Z.ker => γ u) := by
  let f := γ.toMonoidHom.comp Z.ker.subtype
  have k : IsCompact (f.range : Set GalQ) :=
    isCompact_range (γ.continuous.comp continuous_subtype_val)
  intro g
  by_contra bad
  obtain ⟨t, ht⟩ := separate_compact levels_separate k (show g ∉ f.range from bad)
  let U := (f.range.map t.q).comap t.q
  have op : IsOpen (U : Set GalQ) := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    refine ⟨_, fun y hy => ?_, t.fibre (t.q x), rfl⟩
    change t.q y ∈ f.range.map t.q
    rw [show t.q y = t.q x from hy]
    exact hx
  have full := open_supergroup data U op fun u => ⟨γ u, ⟨u, rfl⟩, rfl⟩
  obtain ⟨x, m, e⟩ : g ∈ U := full.symm ▸ Subgroup.mem_top _
  exact ht x m e.symm

theorem matches_onto {L : Lin} [World L] [Sheaves L] [Places L]
    {c : GaussianFoundations.Curve L Z} [MovingDivisors c] [Graphs c] [GraphBoxes c]
    (h : Matches γ c) : Function.Surjective γ := by
  have := Zeros.riemann Main.riemann
  obtain ⟨_, cross⟩ := Cross.exists_crosses c.square
  obtain ⟨_, data⟩ := h.setting cross
  intro g
  obtain ⟨u, eq⟩ := setting_onto data g
  exact ⟨u, eq⟩

end ReturnComparison.Gaussian
