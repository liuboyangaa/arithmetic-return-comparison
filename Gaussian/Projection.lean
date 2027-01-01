import Gaussian.Pair
import Gaussian.Main

/-! Rigidity of the Galois projection. The full comparison of Langlands
groups would also have to compare the kernels of these projections. -/
noncomputable section
namespace ReturnComparison.Gaussian
open MeasureTheory Filter ShtukaTheory
open GaussianFoundations
open GaussianFoundations.Motives.Conductors (Setting Matches TrueAt)

variable {Z : Flow} {γ δ : Z →ₜ* GalQ} {E : Zeros.Energy Z}
  {κ : Measure Z} {S : Zeros.Spectrum Z}

/-- A fixed-field version which is independent of all Gaussian axioms. -/
theorem conjugator_of_fixed {G : Type} [Group G] {π ρ : G →* GalQ}
    (sur : Function.Surjective π) (fwd : ∀ z, Transfers (π z) (ρ z))
    (rev : ∀ z, Transfers (ρ z) (π z)) :
    ∃! a : GalQ, ∀ z, ρ z * a = a * π z := by
  obtain ⟨d, h⟩ := simultaneous two_tests sur fwd rev
  exact ⟨d, h, fun _ l => simultaneous_unique two_tests sur l h⟩

/-- Only the crossing measure and one source spectrum need be supplied.
The candidate need only pass the large-prime tests. -/
theorem conjugator_of_large (h : Setting E κ S γ)
    (k : ∀ U : Subgroup GalQ, IsOpen (U : Set GalQ) →
      ∀ᶠ p : ℕ in atTop, p.Prime → TrueAt κ δ U p) :
    ∃! a : GalQ, ∀ z, δ z * a = a * γ z := by
  have := Zeros.riemann Main.riemann
  have b : Setting E κ S δ := ⟨h.crosses, h.gives, h.integral, k⟩
  have sur : Function.Surjective γ := by
    intro g
    obtain ⟨u, eu⟩ := setting_onto h g
    exact ⟨u, eu⟩
  exact conjugator_of_fixed (π := γ.toMonoidHom) (ρ := δ.toMonoidHom)
    sur (move_fixed h b) (move_fixed b h)

variable {L : Lin} [World L] [Sheaves L] [Places L]
  {c : GaussianFoundations.Curve L Z} [MovingDivisors c] [Graphs c] [GraphBoxes c]

theorem projection_unique (h : Matches γ c) (k : Matches δ c) :
    ∃! a : GalQ, ∀ z, δ z * a = a * γ z := by
  obtain ⟨_, data⟩ := h.setting c.crosses_total
  obtain ⟨_, other⟩ := k.setting c.crosses_total
  exact conjugator_of_large data other.large

theorem conjugate_matches (h : Matches γ c) {a : GalQ} (eq : ∀ z, δ z * a = a * γ z) :
    Matches δ c := by
  refine ⟨h.arithmetic, fun F nf gal => ?_⟩
  have norm := (InfiniteGalois.normal_iff_isGalois F).mpr gal
  filter_upwards [h.large F] with p hp prime
  obtain ⟨D, inst, x, len, σ, f, ret⟩ := hp prime
  refine ⟨D, inst, x, len, _, f.conj a, fun z m step => ?_⟩
  have l := norm.conj_mem _ (ret z m step) a
  rw [show δ z = a * γ z * a⁻¹ from eq_mul_inv_iff_mul_eq.mpr (eq z)]
  convert l using 1
  group

theorem projection_iff (h : Matches γ c) :
    Matches δ c ↔ ∃! a : GalQ, ∀ z, δ z * a = a * γ z :=
  ⟨projection_unique h, fun k => conjugate_matches h k.exists.choose_spec⟩

omit [MovingDivisors c] [Graphs c] [GraphBoxes c] in
/-- This comparison is pointwise whenever the two reconstructions exist. -/
theorem place_alignment {a : GalQ} (eq : ∀ z, δ z * a = a * γ z)
    {x : L.Place} {p : ℕ} {v w : AlgebraicPrime}
    (hv : Realizes γ c x p v) (hw : Realizes δ c x p w) : a • v = w := by
  have first := first_of_realizes hw
  obtain ⟨_, hp, e, _⟩ := hv
  have hx := (local_first hp).mpr (AlgebraicPrime.isFrob_frob hp)
  have n := positive_ne_one hp one_pos (by simpa using hx :
    v.frob ∈ slice (localGroup v hp) ((1 : ℕ) : ℤ))
  rw [← e] at hx
  obtain ⟨z, m, t, hz⟩ := (read_place _ _).mp hx
  have f := first z m (by simpa using t)
  have d : a * v.frob * a⁻¹ = δ z := by rw [← hz, ← eq, mul_inv_cancel_right]
  rw [← d] at f
  refine fixed_unique ?_ ((AlgebraicPrime.isFrob_frob hp).conj a).smul_eq f.smul_eq
  intro bad
  exact n (by simpa [mul_assoc] using congrArg (a⁻¹ * · * a) bad)

theorem projection_and_places (h : Matches γ c) (k : Matches δ c) :
    ∃! a : GalQ, (∀ z, δ z * a = a * γ z) ∧ ∀ p : Nat.Primes,
      ∀ᵐ x ∂curveLaw c p, ∃ v : AlgebraicPrime,
        Realizes γ c x p v ∧ Realizes δ c x p (a • v) := by
  obtain ⟨a, eq, only⟩ := projection_unique h k
  refine ⟨a, ⟨eq, fun p => ?_⟩, fun _ m => only _ m.1⟩
  filter_upwards [gaussian_return h p, gaussian_return k p] with x hx kx
  obtain ⟨v, hv, _⟩ := hx
  obtain ⟨w, hw, _⟩ := kx
  exact ⟨v, hv, by rw [place_alignment eq hv hw]; exact hw⟩

end ReturnComparison.Gaussian
