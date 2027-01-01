import Gaussian.Calibration
import Motives.AbelianVarieties.Model.BaseHypothesis

/-! Consequences for the original Tied and Base records. The rigidity
argument uses the weak frob field only above the exceptional primes. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory ShtukaTheory.ModelOverPrimes MeasureTheory Filter
open GaussianFoundations
open GaussianFoundations.Integers (placesOver)
open AbelianMotives (Base)

variable {Z : Flow} {γ δ : Z →ₜ* GalQ} {L : Lin} [World L] [Sheaves L] [Places L]
  {A : Zones L} {c : GaussianFoundations.Curve L Z}

theorem tied_residue (h : Tied A c γ) (p : Nat.Primes) (big : 5 ≤ p.val) :
    ∀ᵐ x ∂placesOver A.primes p, ∀ z ∈ c.stab x, Z.pos z = Real.log p →
      ∀ f : GalQ, (mark A p x).IsFrob f → f⁻¹ * γ z ∈ Motives.inertia p := by
  filter_upwards [ae_mark A p, h.frob p big] with x sel rel z m step f hf
  obtain ⟨σ, hs, i⟩ := rel _ ((sel _).mpr rfl) z m step
  have k : f⁻¹ * σ ∈ Motives.inertia p := by
    rw [← mark_prime A p x]
    exact subset_closure (Subgroup.subset_closure (hf.isInertia hs).isInertia)
  simpa [mul_assoc] using mul_mem k i

theorem tied_common (h : Tied A c γ) (k : Tied A c δ)
    (p : Nat.Primes) (big : 5 ≤ p.val) : CommonWeak γ δ A p := by
  have := Zeros.riemann Main.riemann
  have len := law_length h.isMatch.arithmetic p
  rw [← law_eq (h.ord_eq p big)] at len
  filter_upwards [len, tied_residue h p big, tied_residue k p big] with x l u v
  obtain ⟨z, m, step⟩ := l.mem
  exact ⟨z, fun f hf => ⟨u z m step f hf, v z m step f hf⟩⟩

/-- Even the weak condition in the original source specifies at most one
projection for a fixed curve equipped with fixed zones. -/
theorem tied_unique (h : Tied A c γ) (k : Tied A c δ) : γ = δ := by
  refine weak_projection_unique (A := A) h.isMatch k.isMatch ?_
  filter_upwards [eventually_ge_atTop 5] with p big hp
  exact tied_common h k ⟨p, hp⟩ big

/-- The full construction will supply this stronger property, which is
not a field of the bare Base structure. -/
def ExactBase (B : Base) : Prop :=
  ∀ p : Nat.Primes, B.zones.primes.ord p =ᵐ[volume] B.R.curve.ord p ∧
    Stable B.E.galois B.R.curve B.zones p

theorem base_return (B : Base) (p : Nat.Primes) :
    ∀ᵐ x ∂curveLaw B.R.curve p, ∃! v : AlgebraicPrime, Realizes B.E.galois B.R.curve x p v :=
  gaussian_return B.tied.isMatch p

theorem base_criterion (B : Base) (p : Nat.Primes) (big : 5 ≤ p.val) :
    Stable B.E.galois B.R.curve B.zones p ↔
      ∀ᵐ x ∂curveLaw B.R.curve p, Realizes B.E.galois B.R.curve x p (mark B.zones p x) :=
  zone_criterion B.tied.isMatch B.zones p (B.tied.ord_eq p big)

theorem exact_mark {B : Base} (h : ExactBase B) (p : Nat.Primes) :
    MeasurePreserving (mark B.zones p) (curveLaw B.R.curve p) (AlgebraicPrime.lawAt p) ∧
    ∀ᵐ x ∂curveLaw B.R.curve p, ∀ v : AlgebraicPrime,
      Realizes B.E.galois B.R.curve x p v ↔ v = mark B.zones p x := by
  obtain ⟨ord, st⟩ := h p
  refine ⟨mark_curve _ _ ord, ?_⟩
  filter_upwards [(zone_criterion B.tied.isMatch B.zones p ord).mp st] with x hx v
  exact ⟨fun k => realizes_unique k hx, fun e => e.symm ▸ hx⟩

end ReturnComparison.Gaussian
