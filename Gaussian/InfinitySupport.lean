import Gaussian.PairTest

/-! Finite positivity detects the two allowed conjugacy classes.
No moment computation is made at the identity of the time axis. -/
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

variable {t : Level GalQ} {g : GalQ} {z : Z}

def classError (h : ComplexAt v c) (t : Level GalQ) (g : GalQ) : ℝ :=
  fixedCount t.q.ker 1 * (fixedCount (pairTest h t) c - fixedCount (pairTest h t) g) +
    (fixedCount (pairTest h t) 1 - fixedCount (pairTest h t) c) * fixedCount t.q.ker g

theorem error_class (h : ComplexAt v c) (t : Level GalQ) (g : GalQ) :
    0 ≤ classError h t g ∧ (classError h t g = 0 ↔ t.q g = 1 ∨ g ∈ classAt t c) := by
  unfold classError
  by_cases n : t.q g = 1
  · have e := n.trans (map_one t.q).symm
    rw [fixed_modulo (pair_le h t) e,fixed_modulo le_rfl e]
    constructor
    · exact le_of_eq (by ring)
    · exact iff_of_true (by ring) (.inl n)
  · rw [kernel_counter n,pair_count h n]
    have p := fixed_positive (H := t.q.ker) (t.fibre 1) (one_mem _)
    have q := fixed_positive (pair_open h t) (g := c) (.inr rfl)
    split_ifs with m
    · simp [m]
    · simp only [sub_zero,mul_zero,add_zero,or_iff_right n]
      have k := mul_pos p q
      exact ⟨k.le,iff_of_false k.ne' m⟩

theorem error_identity (h : ComplexAt v c) (t : Level GalQ) (γ : Z →ₜ* GalQ) :
    (fun z => classError h t (γ z)) =
      fun z => (fixedCount (pairTest h t) 1 - fixedCount (pairTest h t) c) *
          archTrace c t.q.ker γ z -
        fixedCount t.q.ker 1 * archTrace c (pairTest h t) γ z := by
  funext z
  unfold classError archTrace archWeight
  by_cases k : t.q c = 1
  · rw [fixed_modulo (pair_le h t) (k.trans (map_one t.q).symm)]
    ring
  · rw [kernel_counter k]
    ring

theorem class_error_zero [Riemann] (s : Splits κ D μ) (data : Setting E κ S γ)
    (h : ComplexAt v c) (m : z ∈ D none) (p : 0 < Z.pos z) (t : Level GalQ) :
    classError h t (γ z) = 0 := by
  obtain ⟨W,k,w,u⟩ := positive_window s m p
  have o : IsOpen (t.q.ker : Set GalQ) := t.fibre 1
  have l := (arch_integrable s c γ _ o k w).const_mul
    (fixedCount (pairTest h t) 1 - fixedCount (pairTest h t) c)
  have r := (arch_integrable s c γ _ (pair_open h t) k w).const_mul (fixedCount t.q.ker 1)
  have i : Integrable (fun z => classError h t (γ z)) ((μ none).restrict (Z.pos ⁻¹' W)) := by
    rw [error_identity]
    exact l.sub r
  have e : ∫ z in Z.pos ⁻¹' W, classError h t (γ z) ∂μ none = 0 := by
    rw [error_identity,integral_sub l r,integral_const_mul,integral_const_mul,
      infinity_mean s data h _ o k w,infinity_mean s data h _ (pair_open h t) k w]
    ring
  have ct : Continuous (fun z => classError h t (γ z)) := by
    have cK : Continuous (fixedCount t.q.ker) := fixed_continuous _ o
    have cR : Continuous (fixedCount (pairTest h t)) := fixed_continuous _ (pair_open h t)
    unfold classError
    fun_prop
  by_contra n
  have pos : 0 < ∫ z in Z.pos ⁻¹' W, classError h t (γ z) ∂μ none :=
    (integral_pos_iff_support_of_nonneg (fun y => (error_class h t (γ y)).1) i).mpr
      ((Measure.mem_support_iff_forall z).mp u _ (ct.isOpen_support.mem_nhds n))
  exact pos.ne' e

end ReturnComparison.Gaussian
