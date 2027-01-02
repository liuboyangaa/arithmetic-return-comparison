import Gaussian.RelativeTests

noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Lin.Sub
open ShtukaTheory ShtukaTheory.ModelOverPrimes
open Filter Scalars
open scoped Classical
namespace ScalarActions
variable {L : Lin} [World L] {A B : Zones L} {f g : L.Map Unit Unit}
    {U V W : L.Div} {x y : Qbar} {a b : ℕ → Qbar}

open AbelianMotives.BaseExistence₄ GaussianFoundations.Large
open MeasureTheory GaussianFoundations.Places
open GaussianFoundations.Integers (placesOver)
open GaussianFoundations.Motives (ae_liesOver ordAt)
open scoped ENNReal
variable {σ : GalQ}

variable [Sheaves L] [Places L]

theorem ZeroCost.weight (h : ZeroCost A B σ) (r : Nat.Primes) :
    A.D.ord r =ᵐ[volume] B.D.ord r := by
  obtain ⟨x,t,n,p,k,e⟩ := rational_probe (natOf_spec r)
  have q := (h x n).sup (Same.refl 0)
  rw [k σ,← div_pos A (log_simple n),← div_pos B (log_simple n),e,
    A.div_smul _ (simple_over _),B.div_smul _ (simple_over _)] at q
  have u := q.smul t⁻¹
  rw [inv_smul_smul₀ p.ne',inv_smul_smul₀ p.ne'] at u
  exact (same_iff (A.D.div_nonneg r) (B.D.div_nonneg r)).mp u

theorem ZeroCost.selects (h : ZeroCost A B σ)
    {w : L.Place} {u v : AlgebraicPrime} (i : A.Selects w u) (j : B.Selects w v) :
    σ • u = v := by
  suffices u = σ⁻¹ • v by rw [this,smul_inv_smul]
  apply eq_of_expansion
  intro x n b
  have y := (map_ne_zero_iff σ σ.injective).mpr n
  have k : ddeg ((A.div (logSize x) - B.div (logSize (σ x))) ⊔ 0) = 0 := by
    apply le_antisymm _ (divisor_degree_nonneg le_sup_right)
    exact (divisor_degree_mono (sup_le (le_abs_self _) (abs_nonneg _))).trans
      (h x n).le
  exact (expands j y).mp (((expands i n).mpr b).trans_le (invisible_change k w))

theorem ZeroCost.readings (h : ZeroCost A B σ) : SameReadings A B σ := by
  intro r
  have k := h.weight r
  have l : placesOver A.D r = placesOver B.D r :=
    withDensity_congr_ae (k.mono fun _ t => congrArg ENNReal.ofReal t)
  refine ⟨k,?_⟩
  have j := ae_liesOver B.D r
  rw [← l] at j
  filter_upwards [ae_liesOver A.D r,j] with w p q
  exact h.selects (A.selects_prime_of_liesOver (ω := (r,w)) p)
    (B.selects_prime_of_liesOver (ω := (r,w)) q)

end ScalarActions
end ReturnComparison.Gaussian
