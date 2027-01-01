import Gaussian.Projection
import GaussianModel.Foundations.SlidingFunctions.Curves.Covers

/-! A reformulation of Matches. At every sufficiently large prime,
modulo each fixed neighborhood of the identity, it is enough that a
non-null set of points has one compatible return per point. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory Filter Topology
open GaussianFoundations GaussianFoundations.Crossings
open GaussianFoundations.Motives.Conductors (Matches)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow}
  {c : GaussianFoundations.Curve L Z} [MovingDivisors c] [Graphs c] [GraphBoxes c]
  {γ δ : Z →ₜ* GalQ}

def Samples (γ : Z →ₜ* GalQ) (c : GaussianFoundations.Curve L Z)
    [MovingDivisors c] [Graphs c] [GraphBoxes c] : Prop :=
  ∀ U ∈ 𝓝 (1 : GalQ), ∀ᶠ p : Nat.Primes in cofinite, ∃ᵐ x ∂curveLaw c p,
    ∃ z ∈ c.stab x, Z.pos z = Real.log p ∧
      ∃ σ : GalQ, Motives.IsFrobenius p σ ∧ σ⁻¹ * γ z ∈ U

theorem positive_law (ar : c.Arithmetic) (p : Nat.Primes) :
    NeBot (ae (curveLaw c p)) := by
  have := Zeros.riemann Main.riemann
  have := arith ar
  apply Filter.neBot_iff.mpr
  intro h
  have e : ∀ᵐ _x ∂curveLaw c p, False := by
    rw [h]
    simp
  rw [curveLaw, ae_withDensity_iff (measurable_ord c p).ennreal_ofReal] at e
  exact frequently_ord c p (e.mono fun _ k gt => k (ENNReal.ofReal_pos.mpr gt).ne')

theorem samples_of_matches (h : Matches γ c) : Samples γ c := by
  intro U hU
  have := Zeros.riemann Main.riemann
  exact .of_forall fun p => by
    have := positive_law h.arithmetic p
    refine Filter.Eventually.frequently ?_
    filter_upwards [law_length h.arithmetic p, gaussian_return h p] with x l exactAt
    obtain ⟨z, mz, t⟩ := l.mem
    obtain ⟨v, hv, _⟩ := exactAt
    exact ⟨z, mz, t, γ z, (AlgebraicPrime.isFrobenius_iff p.property).mpr
      ⟨v, hv.1, first_of_realizes hv z mz t⟩, by simpa using mem_of_mem_nhds hU⟩

theorem small_inertia [Arith c] {p : Nat.Primes} {Z' : Flow} (q : Motives.Onto Z Z')
    (un : Unramified c q p) :
    ∀ᵐ x ∂curveLaw c p, ∀ u ∈ c.stab x, Z.pos u = 0 → q u = 1 := by
  rw [curveLaw, ae_withDensity_iff (measurable_ord c p).ennreal_ofReal]
  filter_upwards [(unramified_iff c q).mp un] with x a b
  exact a (lt_of_not_ge fun le => b (ENNReal.ofReal_of_nonpos le))

theorem matches_of_samples (ar : c.Arithmetic) (h : Samples γ c) : Matches γ c := by
  have := Zeros.riemann Main.riemann
  have := arith ar
  refine ⟨ar, fun K _ _ => ?_⟩
  have op := K.fixingSubgroup_isOpen
  obtain ⟨Z', q, lie, ker⟩ := Integers.exists_lie_hom
    ((op.preimage γ.continuous).mem_nhds (x := 1) (by simp))
  let r := Motives.Onto.ofHom q
  filter_upwards [Integers.eventually_prime
    ((h _ (op.mem_nhds (one_mem _))).and (eventually_unramified c r lie))] with p good prime
  obtain ⟨f, un⟩ := good prime
  have small := small_inertia r un
  obtain ⟨x, ⟨z, mz, t, σ, F, mem⟩, len, sm⟩ :=
    (f.and_eventually ((law_length ar _).and small)).exists
  refine ⟨_, _, c.place x, len, σ, F, fun u m e => ?_⟩
  have b := ker (z⁻¹ * u) (sm _ (mul_mem (inv_mem mz) m) (by
    change Z.pos u = Real.log ((⟨p, prime⟩ : Nat.Primes) : ℕ) at e
    simp [t, e]))
  change γ (z⁻¹ * u) ∈ K.fixingSubgroup at b
  simpa only [map_mul, map_inv, mul_assoc, mul_inv_cancel_left] using
    K.fixingSubgroup.mul_mem mem b

theorem samples_iff (h : Matches γ c) :
    Samples δ c ↔ ∃! a : GalQ, ∀ z, δ z * a = a * γ z :=
  (Iff.intro (matches_of_samples h.arithmetic) samples_of_matches).trans (projection_iff h)

end ReturnComparison.Gaussian
