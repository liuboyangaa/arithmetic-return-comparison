import Gaussian.ArchDetection

/-! Keep the explicit archimedean multiplier after comparing the
positive prime powers of any reciprocal character. -/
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

theorem local_term_atom (t : IsTerms κ σ a) (h : Full κ) {p j : ℕ}
    (hp : p.Prime) (n : 0 < j) :
    (vonMangoldt (p^j) : ℂ) * a (Real.log (p^j : ℕ)) =
    ∫ z, σ.char z ∂Motives.Conductors.slice κ p j := by
  have : IsFiniteMeasure (Motives.Conductors.slice κ p j) := ⟨by simp [slice_univ h hp n]⟩
  have eq : ∫ z, (σ.char z - a (Z.pos z)) ∂Motives.Conductors.slice κ p j = 0 :=
    t.mean (.singleton _) (by simpa [hp.log_pos]) (by simp [atom_eq hp n])
  have k : (fun z => a (Z.pos z)) =ᵐ[Motives.Conductors.slice κ p j] fun _ => a (j * Real.log p) := by
    filter_upwards [ae_restrict_mem (Z.measurable_pos (.singleton (j * Real.log p)))]
      with z m using congrArg a m
  rw [integral_congr_ae (f := fun z => σ.char z - a (Z.pos z))
      (g := fun z => σ.char z - a (j * Real.log p))
      (k.mono fun z e => congrArg (σ.char z - ·) e),
    integral_sub (Integrable.of_bound (by fun_prop) _ (.of_forall σ.norm_char_le))
      (integrable_const _),integral_const,sub_eq_zero] at eq
  simpa [vonMangoldt_pow hp n,Complex.real_smul, Measure.real,slice_univ h hp n,
    hp.log_pos.le] using eq.symm

theorem matched_coeffs [Riemann] (data : Setting E κ S γ) (t : IsTerms κ σ a)
    (rc : Reciprocal f ψ) (char : σ.char = fun z => f (γ z))
    (prim : ψ.Primitive) (un : ψ.t = 0) :
    logCoeff a = ψ.logCoeff := by
  funext n
  by_cases pp : IsPrimePow n
  · obtain ⟨p,j,hp,hj,rfl⟩ := (isPrimePow_nat_iff _).mp pp
    have l := local_term_atom t (IsFull.out data.crosses data.gives) hp hj
    rw [char,data.terms rc prim un hp hj] at l
    rw [logCoeff,ofReal_div,div_mul_eq_mul_div,l,Hecke.mangoldt,LSeries.logMul,
      ← natCast_log,mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr
        (Real.log_pos (mod_cast pp.one_lt)).ne')]
  have e : HeckeCharacters₂.powers K n = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x m
    exact pp (HeckeCharacters₂.mem_powers.mp m ▸
      (HeckeCharacters₂.isPrimePow_absNorm x.1).pow x.2.ne_zero)
  simp [logCoeff, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr pp,Hecke.logCoeff,e]

theorem arch_character [Riemann] (data : Setting E κ S γ) (t : IsTerms κ σ a)
    (rc : Reciprocal f ψ) (char : σ.char = fun z => f (γ z))
    (prim : ψ.Primitive) (un : ψ.t = 0) (g : Arch b ψ.gamma) :
    ∀ᵐ ξ ∂volume.restrict (Ioi (0 : ℝ)), a ξ = b ξ := by
  obtain ⟨r,n,_,form⟩ := t.formula
  obtain ⟨m,Ξ,xi⟩ := ψ.exists_xi_zero prim (congrFun un _)
  obtain ⟨c,k,_⟩ := exists_completes xi
  obtain ⟨d,bd⟩ := g.bound
  obtain ⟨B,A,e⟩ := g.eq
  refine arch_compare (completes_product form) k g.measurable bd
    (A := A) (B := B + (Real.log ψ.level : ℂ)/2) ?_
  intro s l
  rw [matched_coeffs data t rc char prim un,xi.eq l,Hecke.factor,ψ.series_eq_exp l,
    e s (one_pos.trans l)]
  simp only [ofReal_zero,zero_mul,sub_zero,← exp_add]
  congr 2
  ring

end ReturnComparison.Gaussian
