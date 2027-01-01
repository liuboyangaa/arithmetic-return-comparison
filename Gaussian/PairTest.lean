import Gaussian.InfinityMean

/-! A positive test at infinity using two genuine permutation
characters. The finite observation need not be surjective. -/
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

variable {H : Subgroup GalQ} {g g' : GalQ} {t : Level GalQ}

theorem fixed_modulo (l : t.q.ker ≤ H) (e : t.q g = t.q g') :
    fixedCount H g = fixedCount H g' := by
  have a (y : GalQ ⧸ H) : g • y = g' • y := by
    obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective y
    change (↑(g*b) : GalQ ⧸ H) = ↑(g'*b)
    apply QuotientGroup.eq.mpr
    exact l (MonoidHom.mem_ker.mpr (by simp [e]))
  simp only [fixedCount,a]

theorem fixed_positive (op : IsOpen (H : Set GalQ)) (m : g ∈ H) :
    0 < fixedCount H g := by
  have := H.quotient_finite_of_isOpen op
  have n : 0 < (MulAction.fixedBy (GalQ ⧸ H) g).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨(1 : GalQ),QuotientGroup.eq.mpr
      (by simpa using H.inv_mem m)⟩
  exact Nat.cast_pos.mpr n

theorem fixed_vanish (h : ∀ b : GalQ, b*g*b⁻¹ ∉ H) : fixedCount H g = 0 := by
  have emp : IsEmpty {x : GalQ ⧸ H // g • x = x} := by
    constructor
    rintro ⟨x,m⟩
    obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective x
    have eq : (↑b : GalQ ⧸ H) = ↑(g*b) := m.symm
    exact h b⁻¹ (by simpa [mul_assoc] using QuotientGroup.eq.mp eq)
  simp [fixedCount]

theorem kernel_counter (n : t.q g ≠ 1) : fixedCount t.q.ker g = 0 := by
  apply fixed_vanish
  intro b m
  have e := MonoidHom.mem_ker.mp m
  rw [map_mul,map_mul,map_inv,mul_inv_eq_one,mul_eq_left] at e
  exact n e

def pairTest (h : ComplexAt v c) (t : Level GalQ) : Subgroup GalQ where
  carrier := {g | t.q g = 1 ∨ t.q g = t.q c}
  one_mem' := .inl (map_one _)
  mul_mem' := by
    intro x y hx hy
    change t.q (x*y) = 1 ∨ t.q (x*y) = t.q c
    have k : t.q c * t.q c = 1 := (map_mul _ _ _).symm.trans
      ((congrArg t.q h.square).trans (map_one _))
    rcases hx with a|a <;> rcases hy with b|b <;> simp [a,b,k]
  inv_mem' := by
    intro x hx
    change t.q x⁻¹ = 1 ∨ t.q x⁻¹ = t.q c
    have k : c⁻¹ = c := inv_eq_of_mul_eq_one_right h.square
    rcases hx with a|a
    · simp [a]
    · rw [map_inv,a,← map_inv,k]
      exact .inr rfl

theorem pair_open (h : ComplexAt v c) (t : Level GalQ) :
    IsOpen (pairTest h t : Set GalQ) := (t.fibre 1).union (t.fibre (t.q c))

theorem pair_le (h : ComplexAt v c) (t : Level GalQ) : t.q.ker ≤ pairTest h t :=
  fun _ m => Or.inl m

theorem pair_count (h : ComplexAt v c) (n : t.q g ≠ 1) :
    fixedCount (pairTest h t) g = if g ∈ classAt t c then fixedCount (pairTest h t) c else 0 := by
  split_ifs with m
  · obtain ⟨b,k⟩ := m
    exact (fixed_conj _ b g).symm.trans (fixed_modulo (pair_le h t) k.symm)
  · apply fixed_vanish
    intro b k
    rcases k with e|e
    · rw [map_mul,map_mul,map_inv,mul_inv_eq_one,mul_eq_left] at e
      exact n e
    · exact m ⟨b,e.symm⟩

end ReturnComparison.Gaussian
