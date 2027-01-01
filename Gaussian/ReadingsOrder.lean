import Gaussian.NoOtherMass

/-! Weighted equality of the marks implies equality of the orders
of all nonnegative simple functions, including scalar tests. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Lin.Sub
open GaussianFoundations.Places
open GaussianFoundations.Motives (ordAt HasOrder ae_ordAt ordAt_add ordAt_inf eq_of_ae_place continuous_ordAt)
open ShtukaTheory ShtukaTheory.ModelOverPrimes
open Filter MeasureTheory Topology
open scoped ENNReal
namespace Scalars
variable {L : Lin} [World L] {A B : Zones L} {f g : L.Map Unit Unit} {U V : L.Div}
variable [Sheaves L] [Places L] {w : L.Place} {u v : AlgebraicPrime}
variable {M : Mx A} {N : Mx B} {a : GalQ}
open GaussianFoundations.Integers (placesOver)
open GaussianFoundations.Motives (ae_hasOrder ae_liesOver)

theorem readings_order (h : SameReadings A B a)
    {φ ψ : AlgebraicPrime → ℝ} (s : AlgebraicPrime.Simple φ)
    (t : AlgebraicPrime.Simple ψ) (n : 0 ≤ φ) (k : 0 ≤ ψ)
    (e : ∀ u, φ u = ψ (a • u)) :
    order (A.div φ) =ᵐ[volume] order (B.div ψ) := by
  filter_upwards [reading_pointwise h,ae_hasOrder (A.div_nonneg s n),
    ae_hasOrder (B.div_nonneg t k)] with w m p q
  by_cases j : ∃ r, 0 < A.D.ord r w
  · obtain ⟨r,b⟩ := j
    obtain ⟨l,i,f,g⟩ := m r
    have u := p.unique (A.hasOrder_div_prime_mul (ω := (r,w)) i b s n)
    have v := q.unique (B.hasOrder_div_prime_mul (ω := (r,w)) f (l ▸ b) t k)
    rw [u,v,e,g b,l]
  push Not at j
  have z (r) : A.D.ord r w = 0 := le_antisymm (j r) (m r).2.1.nonneg
  rw [no_other_mass (A := A) (fun r => (m r).2.1.congr (z r)) s p,
    no_other_mass (A := B) (fun r => (m r).2.2.1.congr
      ((m r).1.symm.trans (z r))) t q]

theorem readings_response (h : SameReadings A B a) {x : Qbar} (n : x ≠ 0) :
    order (A.div (logSize x) ⊔ 0) =ᵐ[volume] order (B.div (logSize (a x)) ⊔ 0) := by
  have l := (map_ne_zero_iff a a.injective).mpr n
  rw [← div_pos A (log_simple n),← div_pos B (log_simple l)]
  refine readings_order h (simple_pos (log_simple n)) (simple_pos (log_simple l))
    le_sup_right le_sup_right (fun u => ?_)
  simp [logSize,AlgebraicPrime.smul_abs]

end Scalars
end ReturnComparison.Gaussian
