import Gaussian.ArchClasses

/-! Complex conjugation is actually present. Once it occurs, the
whole image must centralize it and hence preserve its unique place. -/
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
open scoped Classical ComplexConjugate
variable {ι : Qbar →+* ℂ} {v : AlgebraicPrime} {c : GalQ}

variable {D : Spot → Subgroup Z} {μ : Spot → Measure Z} {W : Set ℝ}

theorem infinity_nontrivial [Riemann] (s : Splits κ D μ) (data : Setting E κ S γ)
    (h : ComplexAt v c) : ∃ z ∈ D none, γ z ≠ 1 := by
  by_contra! all
  obtain ⟨t,n⟩ := levels_separate _ _ h.nontrivial
  rw [map_one] at n
  have o : IsOpen (t.q.ker : Set GalQ) := t.fibre 1
  obtain ⟨x,m,r⟩ := (s.periods none).ge (show (1:ℝ) ∈ Spot.periods none from trivial)
  have p : 0 < Z.pos x := r.symm ▸ one_pos
  obtain ⟨W,w,k,b⟩ := positive_window s m p
  let ν := (μ none).restrict (Z.pos ⁻¹' W)
  let f (z : Z) := fixedCount t.q.ker 1 * (1 - Real.exp (-|Z.pos z|)) / 2
  have eq : archTrace c t.q.ker γ =ᵐ[ν] f := by
    filter_upwards [ae_restrict_of_ae (s.mem none)] with z l
    unfold archTrace archWeight f
    rw [all z l.1,kernel_counter n]
    ring
  have int : Integrable f ν := (arch_integrable s c γ _ o w k).congr eq
  have ct : Continuous f := by
    have a := Z.continuous_pos
    unfold f
    fun_prop
  have pos := fixed_positive o (one_mem _)
  have nz : f x ≠ 0 := (div_pos (mul_pos pos
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (abs_pos.mpr p.ne'))))) two_pos).ne'
  have nn (z : Z) : 0 ≤ f z := div_nonneg (mul_nonneg pos.le
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))))) zero_le_two
  have u : 0 < ∫ z, f z ∂ν := (integral_pos_iff_support_of_nonneg nn int).mpr
    ((Measure.mem_support_iff_forall x).mp b _ (ct.isOpen_support.mem_nhds nz))
  exact u.ne' ((integral_congr_ae eq.symm).trans (infinity_mean s data h _ o w k))

def ArchCarries (γ : Z →ₜ* GalQ) (H : Subgroup Z) (v : AlgebraicPrime) : Prop :=
  ∃ c, ComplexAt v c ∧ ∀ (u : ℝ) (g : GalQ),
    (∃ z ∈ H, Z.pos z = u ∧ γ z = g) ↔ g = 1 ∨ g = c

theorem arch_exists [Riemann] (s : Splits κ D μ) (data : Setting E κ S γ) :
    ∃ v, ArchCarries γ (D none) v := by
  obtain ⟨c,h⟩ := complex_at (AlgebraicPrime.base_p (p := 0) (.inl rfl))
  obtain ⟨z,m,n⟩ := infinity_nontrivial s data h
  obtain ⟨b,e⟩ := (arch_class s data h m).resolve_left n
  have a := h.moves b
  rw [← e] at a
  have fix : γ z • (b • AlgebraicPrime.base 0) = b • AlgebraicPrime.base 0 :=
    (a.stabilizer _).mpr (.inr rfl)
  refine ⟨_,γ z,a,fun u g => ⟨?_,?_⟩⟩
  · rintro ⟨y,l,_,rfl⟩
    have comm : γ z * γ y = γ y * γ z := by
      have t := arch_square s data h (mul_mem m l)
      rw [map_mul] at t
      calc
        _ = (γ z * γ y)⁻¹ := (inv_eq_of_mul_eq_one_right t).symm
        _ = _ := by rw [mul_inv_rev,inv_eq_of_mul_eq_one_right (arch_square s data h m),
          inv_eq_of_mul_eq_one_right (arch_square s data h l)]
    apply (a.stabilizer _).mp
    apply fixed_unique n _ fix
    rw [← mul_smul,comm,mul_smul,fix]
  · rintro (rfl | rfl)
    · exact arch_times s data h u
    · obtain ⟨y,l,t,w⟩ := arch_times s data h (u - Z.pos z)
      exact ⟨y*z,mul_mem l m,by rw [Z.pos_mul,t];ring,by rw [map_mul,w,one_mul]⟩

end ReturnComparison.Gaussian
