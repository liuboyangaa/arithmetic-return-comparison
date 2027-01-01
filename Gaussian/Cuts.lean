import Gaussian.Relative

/-! Read an arithmetic prime cut directly as a function of the crossing
measure. This recovers its order, including its normalization by log p.
The cut on the Gaussian side satisfies the original regularity predicate. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory ShtukaTheory.ModelOverPrimes MeasureTheory Set Filter
open GaussianFoundations GaussianFoundations.Crossings GaussianFoundations.Cross
open GaussianFoundations.Motives.Conductors (Matches)
open scoped Classical

variable {Z : Flow} {L : Lin} [World L] [Sheaves L] [Places L]
  {c : GaussianFoundations.Curve L Z} {γ : Z →ₜ* GalQ}
  {p : Nat.Primes} {j : ℕ} {B : Set AlgebraicPrime}
  {f : L.Place → AlgebraicPrime}

def cut (A : Zones L) (p : Nat.Primes) (B : Set AlgebraicPrime) : L.Place → ℝ :=
  Places.order (A.div (oneOn p B))

theorem cut_eq (A : Zones L) (p : Nat.Primes) (l : AlgebraicPrime.LocConst (· ∈ B)) :
    cut A p B =ᵐ[volume] (mark A p ⁻¹' B).indicator (A.primes.ord p) := by
  have h := A.ae_order_oneOn (rationalPrimeOfIndex p) l
  rw [natOf_rpOf_of_prime (.inr p.property)] at h
  filter_upwards [h] with x e
  unfold cut
  rw [e,PrimeDivisors.ord,A.div_rpOf_eq_primes_div]
  by_cases k : mark A p x ∈ B <;>
    simp only [PrimeDivisors.ord,indicator,mem_preimage,mem_ofPred_eq,Pi.one_apply] <;>
    unfold mark at * <;> simp [k]

variable [MovingDivisors c] [Graphs c] [GraphBoxes c]

def recoveredCut (γ : Z →ₜ* GalQ) (c : GaussianFoundations.Curve L Z)
    [MovingDivisors c] [Graphs c] [GraphBoxes c] (p : Nat.Primes) (j : ℕ)
    (B : Set AlgebraicPrime) (x : L.Place) : ℝ :=
  (c.κ x).real (crossingPart γ p j (decode p j ⁻¹' B)) / Real.log p

theorem regular_cut (h : Matches γ c) (n : 0 < j) (p : Nat.Primes)
    (b : MeasurableSet B) : c.Regular (recoveredCut γ c p j B) := by
  have := Zeros.riemann Main.riemann
  have := arith h.arithmetic
  have m := measurable_part γ p j (decode_measurable p n b)
  have fin := measure_ne_top_of_subset
    (show crossingPart γ p j (decode p j ⁻¹' B) ⊆ level Z (j * Real.log p)
      from inter_subset_right)
    (c.crosses_total.radon.level (mul_pos (Nat.cast_pos.mpr n) (log_pos p)).ne')
  rw [show recoveredCut γ c p j B = (fun x =>
    (c.κ x).real (crossingPart γ p j (decode p j ⁻¹' B)) * (Real.log p)⁻¹) from
    funext fun _ => div_eq_mul_inv _ _]
  exact regular_real c m fin (inv_nonneg.mpr (log_pos p).le)

theorem recoveredCut_eq (h : Matches γ c) (n : 0 < j)
    (r : ∀ᵐ x ∂curveLaw c p, Realizes γ c x p (f x)) (B : Set AlgebraicPrime) :
    recoveredCut γ c p j B =ᵐ[volume] (f ⁻¹' B).indicator (c.ord p) := by
  have := Zeros.riemann Main.riemann
  have := arith h.arithmetic
  have a := ae_return_data h r
  rw [curveLaw,ae_withDensity_iff (measurable_ord c p).ennreal_ofReal] at a
  filter_upwards [a,part_zero h p n (decode p j ⁻¹' B)] with x k z
  unfold recoveredCut Measure.real
  by_cases po : ENNReal.ofReal (c.ord p x) = 0
  · have b := le_antisymm (ENNReal.ofReal_eq_zero.mp po) (ord_nonneg c p x)
    rw [z po]
    by_cases m : f x ∈ B <;> simp [m,b]
  have d := k po
  have e := decoded_mass n d.exactAt d.atPrime.toIsLocal (d.mass j n) 1 B
  simp only [one_mul,inv_one,mul_one,one_smul] at e
  rw [crossingPart, show γ ⁻¹' (decode p j ⁻¹' B) = (fun z => decode p j (γ z)) ⁻¹' B from rfl, e]
  by_cases b : f x ∈ B
  · simp [b,ENNReal.toReal_ofReal d.total.le, mul_div_cancel_left₀ _ (log_pos p).ne']
  · simp [b]

theorem cut_whole (h : Matches γ c) (n : 0 < j) (p : Nat.Primes) :
    recoveredCut γ c p j univ =ᵐ[volume] c.ord p := by
  obtain ⟨_,_,_,r⟩ := recovered_law h p
  simpa using recoveredCut_eq h n r univ

end ReturnComparison.Gaussian
