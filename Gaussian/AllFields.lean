import Gaussian.ReturnWeights

/-! An ordinary group isomorphism preserving rational character tests
automatically realizes ALL the pointed field comparisons. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GeneralLinearForms.Unique GaussianFoundations Function Set Filter Topology
open LocalLanglandsTheory
open scoped Classical
namespace Parameters
open Twisted
variable {D D' : Datum} {K : Type} [Field K] [NumberField K] {η : K →+* Qb}
    {u : Spectrum.positive (fieldGroup D η)} {u' : Spectrum.positive (fieldGroup D' η)}
variable {e : D.Z ≃ₜ* D'.Z} {f g : D.Z → ℂ}
variable (a : ∀ x, D'.gal (e x) = D.gal x)
variable [Fintype (D.Z ⧸ fieldGroup D η)]

include a in
theorem weighted_transfer (h : Correspondence D baseQ) (q : RationalRead e)
    (k : Correspondence D η) (l : Correspondence D' η)
    (r : recording D η u = recording D' η u') {ψ : GQ → ℂ} (d : Line (fixing η) ψ) :
    total (fieldGroup D η) (galmap D) ψ (extendZero u) =
    total (fieldGroup D η) (galmap D) ψ (extendZero u' ∘ e) := by
  refine rational_bridge h q
    (total_repr (field_open D η) (at_field D η) d (zero_char u))
    (total_repr (field_open D η) (at_field D η) d (pulled_char a u')) ?_
  filter_upwards [rational_returns a k l r] with p w s j
  exact Finset.sum_congr rfl fun i _ =>
    congrArg₂ (· * ·) (pulled_weight a s ψ i) (w s j i)

include a in
omit [Fintype (D.Z ⧸ fieldGroup D η)] in
theorem all_fields (o : IsOpenMap D.gal) (h : Correspondence D baseQ) (q : RationalRead e)
    (k : Correspondence D η) (l : Correspondence D' η)
    (r : recording D η u = recording D' η u') (x : fieldGroup D η) :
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
    have g := congrFun (weighted_transfer a h q k l r d) z
    simp only [total] at g
    simp only [total,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,g,sub_self]
  exact (zero_on u x).symm.trans (y.trans (zero_on u' ⟨e x,(lies_iff a η _).mpr x.property⟩))

end Parameters
end ReturnComparison.Gaussian
