import Gaussian.UniformSheets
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
theorem uniform_returns
    (r : UniformLifts u u') :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ s : Test baseQ, s.p = p →
      ∀ i : D.Z ⧸ fieldGroup D η,
        extendZero u (Twisted.branch i (s.value D).val) =
          (extendZero u' ∘ e) (Twisted.branch i (e.symm (s.value D').val)) := by
  let g (i : D.Z ⧸ fieldGroup D η) := i.out⁻¹
  filter_upwards [sheets_uniform baseQ (g := g) (g' := fun i => e (g i))
    (fun _ => (a _).symm) r] with p b s t i
  have m := congrFun (congrFun (b s t) i) 1
  simpa only [sheetTable,Twisted.branch,comp_apply,g,pow_one,map_mul,map_inv,inv_inv,
    e.apply_symm_apply] using m

include a in
theorem uniform_transfer (h : Correspondence D baseQ) (q : RationalRead e)
    (r : UniformLifts u u') {ψ : GQ → ℂ} (d : Line (fixing η) ψ) :
    total (fieldGroup D η) (galmap D) ψ (extendZero u) =
    total (fieldGroup D η) (galmap D) ψ (extendZero u' ∘ e) := by
  refine rational_bridge h q
    (total_repr (field_open D η) (at_field D η) d (zero_char u))
    (total_repr (field_open D η) (at_field D η) d (pulled_char a u')) ?_
  filter_upwards [uniform_returns a r] with p w s j
  exact Finset.sum_congr rfl fun i _ =>
    congrArg₂ (· * ·) (pulled_weight a s ψ i) (w s j i)

include a in
omit [Fintype (D.Z ⧸ fieldGroup D η)] in
theorem detect_uniform (o : IsOpenMap D.gal) (h : Correspondence D baseQ) (q : RationalRead e)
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
    have g := congrFun (uniform_transfer a h q r d) z
    simp only [total] at g
    simp only [total,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,g,sub_self]
  exact (zero_on u x).symm.trans (y.trans (zero_on u' ⟨e x,(lies_iff a η _).mpr x.property⟩))

end Parameters
end ReturnComparison.Gaussian
