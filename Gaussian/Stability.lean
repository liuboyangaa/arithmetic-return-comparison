import Gaussian.Base
import Gaussian.Cuts

/-! A one-sided test on the original zone divisors. No agreement of
prime weights is assumed. A single choice of positive return degree
suffices for all other degrees and forces stability. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory ShtukaTheory.ModelOverPrimes MeasureTheory Set Filter
open GaussianFoundations GaussianFoundations.Crossings GaussianFoundations.Cross
open GaussianFoundations.Motives.Conductors (Matches)
open scoped Classical

variable {Z : Flow} {L : Lin} [World L] [Sheaves L] [Places L]
  {c : GaussianFoundations.Curve L Z} {γ : Z →ₜ* GalQ}
  {p : Nat.Primes} {j : ℕ} {B : Set AlgebraicPrime}
  {A : Zones L} [MovingDivisors c] [Graphs c] [GraphBoxes c]

def BelowCuts (γ : Z →ₜ* GalQ) (c : GaussianFoundations.Curve L Z)
    [MovingDivisors c] [Graphs c] [GraphBoxes c] (A : Zones L)
    (p : Nat.Primes) (j : ℕ) : Prop :=
  ∀ B : Set AlgebraicPrime, AlgebraicPrime.LocConst (· ∈ B) →
    cut A p B ≤ᵐ[volume] recoveredCut γ c p j B

theorem below_orders (h : Matches γ c) (n : 0 < j) (a : BelowCuts γ c A p j) :
    A.primes.ord p =ᵐ[volume] c.ord p := by
  have := Zeros.riemann Main.riemann
  have := arith h.arithmetic
  have b : A.primes.ord p ≤ᵐ[volume] c.ord p := by
    have m : AlgebraicPrime.LocConst (· ∈ (univ : Set AlgebraicPrime)) :=
      AlgebraicPrime.locConst_const True
    have e : cut A p univ =ᵐ[volume] A.primes.ord p := by simpa using cut_eq A p m
    exact e.symm.le.trans ((a univ m).trans (cut_whole h n p).le)
  apply (integral_eq_iff_of_ae_le (Places.integrable_order _) (integrable_ord c p) b).mp
  rw [Places.integral_order (A.primes.div_nonneg p),A.primes.divisorDegree_div,integral_ord]

theorem below_stable (h : Matches γ c) (n : 0 < j) (a : BelowCuts γ c A p j) :
    Stable γ c A p := by
  have := Zeros.riemann Main.riemann
  have := arith h.arithmetic
  have same := below_orders h n a
  apply (zone_criterion h A p same).mpr
  obtain ⟨f,_,pf,r⟩ := recovered_law h p
  have low (U : Set AlgebraicPrime) (m : AlgebraicPrime.LocConst (· ∈ U)) :
      ∀ᵐ x ∂curveLaw c p, mark A p x ∈ U → f x ∈ U := by
    rw [curveLaw,ae_withDensity_iff (measurable_ord c p).ennreal_ofReal]
    filter_upwards [a U m,cut_eq A p m,recoveredCut_eq h n r U,same] with x l e k t po i
    by_contra o
    rw [e,k,indicator_of_mem (show x ∈ mark A p ⁻¹' U from i),
      indicator_of_notMem (show x ∉ f ⁻¹' U from o),t] at l
    exact po (ENNReal.ofReal_eq_zero.mpr l)
  have eq (b : Qbar) (q : ℚ) : ∀ᵐ x ∂curveLaw c p,
      (mark A p x).abs b < (q : ℝ) ↔ (f x).abs b < (q : ℝ) := by
    let U := {v : AlgebraicPrime | v.abs b < (q : ℝ)}
    have m : AlgebraicPrime.LocConst (· ∈ U) :=
      (AlgebraicPrime.locConst_abs b).map fun y => y < (q : ℝ)
    filter_upwards [low U m,low Uᶜ (m.map Not)] with x w y
    exact ⟨w,not_imp_not.mp y⟩
  filter_upwards [r,ae_all_iff.mpr fun b => ae_all_iff.mpr (eq b)] with x w k
  have e : mark A p x = f x := by
    apply AlgebraicPrime.ext ((mark_prime A p x).trans (pf x).symm)
    apply AbsoluteValue.ext
    intro b
    rcases lt_trichotomy ((mark A p x).abs b) ((f x).abs b) with l|l|l
    · obtain ⟨q,s,t⟩ := exists_rat_btwn l
      exact (t.not_ge ((k b q).mp s).le).elim
    · exact l
    · obtain ⟨q,s,t⟩ := exists_rat_btwn l
      exact (t.not_ge ((k b q).mpr s).le).elim
  rwa [e]

theorem stable_cuts (h : Matches γ c) (same : A.primes.ord p =ᵐ[volume] c.ord p)
    (s : Stable γ c A p) (n : 0 < j) (l : AlgebraicPrime.LocConst (· ∈ B)) :
    cut A p B =ᵐ[volume] recoveredCut γ c p j B := by
  have r := (zone_criterion h A p same).mp s
  refine (cut_eq A p l).trans (EventuallyEq.trans ?_ (recoveredCut_eq h n r B).symm)
  filter_upwards [same] with x e
  by_cases m : mark A p x ∈ B <;> simp [m,e]

theorem below_iff (h : Matches γ c) (n : 0 < j) :
    BelowCuts γ c A p j ↔ A.primes.ord p =ᵐ[volume] c.ord p ∧ Stable γ c A p :=
  ⟨fun a => ⟨below_orders h n a,below_stable h n a⟩,
   fun k _ b => (stable_cuts h k.1 k.2 n b).le⟩

theorem base_below_iff (B : AbelianMotives.Base) :
    ExactBase B ↔ ∀ p : Nat.Primes, ∃ j : ℕ, 0 < j ∧ BelowCuts B.E.galois B.R.curve B.zones p j :=
  ⟨fun d p => ⟨1,one_pos,(below_iff B.tied.isMatch one_pos).mpr (d p)⟩,
    fun d p => by obtain ⟨j,n,k⟩ := d p; exact (below_iff B.tied.isMatch n).mp k⟩

end ReturnComparison.Gaussian
