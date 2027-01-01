import Gaussian.InfinitySupport

/-! Lift the two possible conjugacy classes to the whole profinite
group. Square a positive-time element to shift time without changing
the label. This avoids any density assertion at time zero. -/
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

variable {z : Z}

theorem positive_arch [Riemann] (s : Splits κ D μ) (data : Setting E κ S γ)
    (h : ComplexAt v c) (m : z ∈ D none) (p : 0 < Z.pos z) :
    γ z = 1 ∨ ∃ g : GalQ, γ z = g*c*g⁻¹ := by
  by_contra n
  let C := insert (1 : GalQ) (saturation {c})
  have k : IsCompact C := (compact_saturation (isCompact_singleton (x := c))).insert _
  have out : γ z ∉ C := by
    rintro (a | ⟨u,rfl,g,e⟩)
    · exact n (.inl a)
    · exact n (.inr ⟨g,e⟩)
  obtain ⟨t,e⟩ := separate_compact levels_separate k out
  rcases (error_class h t (γ z)).2.mp (class_error_zero s data h m p t) with a | ⟨b,a⟩
  · exact e 1 (.inl rfl) (a.trans (map_one _).symm)
  · apply e _ (Or.inr ⟨c,rfl,b⁻¹,rfl⟩)
    simp only [map_mul,map_inv] at a ⊢
    rw [a]
    group

theorem arch_shift [Riemann] (s : Splits κ D μ) (data : Setting E κ S γ)
    (h : ComplexAt v c) {u : ℝ} (p : 0 < u) :
    ∃ y ∈ D none, Z.pos y = u ∧ γ y = 1 := by
  obtain ⟨y,m,e⟩ := (s.periods none).ge (show u/2 ∈ Spot.periods none from trivial)
  refine ⟨y*y,mul_mem m m,by rw [Z.pos_mul,e];ring,?_⟩
  rw [map_mul]
  rcases positive_arch s data h m (by rw [e];positivity) with a|⟨g,a⟩
  · rw [a,one_mul]
  · rw [a]
    exact (h.moves g).square

theorem arch_times [Riemann] (s : Splits κ D μ) (data : Setting E κ S γ)
    (h : ComplexAt v c) (u : ℝ) :
    ∃ y ∈ D none, Z.pos y = u ∧ γ y = 1 := by
  obtain ⟨a,k,l⟩ := exists_gt (max 0 (-u)) |>.imp fun a => max_lt_iff.mp
  obtain ⟨x,m,t,b⟩ := arch_shift s data h k
  obtain ⟨y,n,r,w⟩ := arch_shift s data h (show 0 < u + a by linarith)
  exact ⟨y*x⁻¹,mul_mem n (inv_mem m),by rw [Z.pos_mul,Z.pos_inv,t,r];ring,
    by rw [map_mul,map_inv,b,w,inv_one,one_mul]⟩

theorem arch_class [Riemann] (s : Splits κ D μ) (data : Setting E κ S γ)
    (h : ComplexAt v c) (m : z ∈ D none) :
    γ z = 1 ∨ ∃ g : GalQ, γ z = g*c*g⁻¹ := by
  obtain ⟨y,n,t,b⟩ := arch_times s data h (1 - Z.pos z)
  simpa only [map_mul,b,mul_one] using
    positive_arch s data h (mul_mem m n) (by rw [Z.pos_mul,t];linarith)

theorem arch_square [Riemann] (s : Splits κ D μ) (data : Setting E κ S γ)
    (h : ComplexAt v c) (m : z ∈ D none) : γ z * γ z = 1 := by
  rcases arch_class s data h m with e|⟨g,e⟩
  · rw [e,one_mul]
  · rw [e]
    exact (h.moves g).square

end ReturnComparison.Gaussian
