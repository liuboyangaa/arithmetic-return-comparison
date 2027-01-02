import Gaussian.NativeRead

/-! Weighted induction uses only injectivity on the rational group.
No automorphic hypothesis is imposed at the field being tested. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GeneralLinearForms.Unique GaussianFoundations Function Set Filter Topology
open LocalLanglandsTheory
open scoped Classical
namespace WeilDescent.Native
open Parameters
open Twisted
variable {D D' : Datum} {K : Type} [Field K] [NumberField K] {η : K →+* Qb}
    {u : Spectrum.positive (fieldGroup D η)} {u' : Spectrum.positive (fieldGroup D' η)}
variable {e : D.Z ≃ₜ* D'.Z} {f g : D.Z → ℂ}
open NumberField
open Maass.Legs (mem_primesAbove exists_pnorm_eq_pow)
open scoped Pointwise


structure TestComparison (D D' : Datum) (e : D.Z ≃ₜ* D'.Z) : Prop where
  lies : ∀ z, D'.gal (e z) = D.gal z
  opens : IsOpenMap D.gal
  base : CompleteTests D
  reads : RationalRead (D := D) (D' := D') e

theorem test_separation (h : CompleteTests D)
    (k : IsUnitaryRepCharacter f) (l : IsUnitaryRepCharacter g)
    (r : ∀ᶠ p : Nat.Primes in cofinite, ∀ s : Test baseQ, s.p = p →
      f (s.value D).val = g (s.value D).val) : f = g := by
  have u : (⟨_,restriction_positive k baseQ⟩ : Spectrum.positive (fieldGroup D baseQ)) =
      ⟨_,restriction_positive l baseQ⟩ := h.1 (recordings_eq.mpr r)
  exact funext fun z => congrFun (congrArg Subtype.val u) ⟨z,base_mem D z⟩

theorem test_bridge (h : CompleteTests D) (q : RationalRead (D := D) (D' := D') e)
    (k : IsUnitaryRepCharacter f) (l : IsUnitaryRepCharacter g)
    (r : ∀ᶠ p : Nat.Primes in cofinite, ∀ s : Test baseQ, s.p = p →
      f (s.value D).val = g (e.symm (s.value D').val)) : f = g := by
  refine test_separation h k l ?_
  filter_upwards [r,q g l] with p b c s u
  exact (b s u).trans (c s u).symm


variable (a : ∀ x, D'.gal (e x) = D.gal x)
variable [Fintype (D.Z ⧸ fieldGroup D η)]


include a in
theorem test_transfer (h : CompleteTests D) (q : RationalRead e)
    (r : UniformLifts u u') {ψ : GQ → ℂ} (d : Line (fixing η) ψ) :
    total (fieldGroup D η) (galmap D) ψ (extendZero u) =
    total (fieldGroup D η) (galmap D) ψ (extendZero u' ∘ e) := by
  refine test_bridge h q
    (total_repr (field_open D η) (at_field D η) d (zero_char u))
    (total_repr (field_open D η) (at_field D η) d (pulled_char a u')) ?_
  filter_upwards [uniform_returns a r] with p w s j
  exact Finset.sum_congr rfl fun i _ =>
    congrArg₂ (· * ·) (pulled_weight a s ψ i) (w s j i)

include a in
omit [Fintype (D.Z ⧸ fieldGroup D η)] in
theorem test_detect (o : IsOpenMap D.gal) (h : CompleteTests D) (q : RationalRead e)
    (r : UniformLifts u u') (x : fieldGroup D η) :
    u.val x = u'.val ⟨e x,(lies_iff a η _).mpr x.property⟩ := by
  have := finite_sheets D η
  let := Fintype.ofFinite (D.Z ⧸ fieldGroup D η)
  have t := detects (fixing_open η) (γ := galmap D) o (at_field D η)
  have b := detected (x := x.val) (f := extendZero u - extendZero u' ∘ e) (at_field D η) t
    ((continuous_zero u).sub ((continuous_zero u').comp e.continuous))
  have y : extendZero u x = (extendZero u' ∘ e) x := by
    apply sub_eq_zero.mp
    refine b ?_ x.property
    intro ψ d z
    have g := congrFun (test_transfer a h q r d) z
    simp only [total] at g
    simp only [total,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,g,sub_self]
  exact (zero_on u x).symm.trans (y.trans (zero_on u' ⟨e x,(lies_iff a η _).mpr x.property⟩))


end WeilDescent.Native
end ReturnComparison.Gaussian
