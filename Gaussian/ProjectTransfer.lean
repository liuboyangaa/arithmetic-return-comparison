import Gaussian.ProjectWeights

noncomputable section
namespace ReturnComparison.Gaussian
namespace Reduction
open GeneralLinearForms.Unique GaussianFoundations Function Set Filter Topology
open LocalLanglandsTheory Parameters Spectrum
open GaussianFoundations.Motives (GalQ)
open WeilDescent WeilDescent.Native
open scoped Classical
variable {D D' : LocalLanglandsTheory.Datum} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
  {A B : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
open Twisted
namespace Map
variable (f : Map D B) {u : positive (fieldGroup D i)} {v : positive (fieldGroup D' i)}
  {e : f.datum.Z ≃ₜ* D'.Z}
variable (l : ∀ x, D'.gal (e x) = f.datum.gal x)

include l in
theorem transferred [Fintype (D.Z ⧸ fieldGroup D i)] (o : IsOpenMap f.π)
    (a : CompleteTests D) (b : RationalRead e) (r : UniformLifts u v)
    {ψ : GQ → ℂ} (d : Line (fixing i) ψ) :
    total (fieldGroup D i) (galmap D) ψ (extendZero u) =
    total (fieldGroup D i) (galmap D) ψ (extendZero v ∘ f.cross e) := by
  refine f.across a o b
    (total_repr (field_open D i) (at_field D i) d (zero_char u))
    (total_repr (field_open D i) (at_field D i) d (f.cross_char l v))
    (f.cross_total v ψ) ?_
  let g (j : D.Z ⧸ fieldGroup D i) := j.out⁻¹
  filter_upwards [sheets_uniform baseQ (g := g) (g' := fun j => f.cross e (g j))
    (fun _ => (f.cross_gal l _).symm) r] with p m s t y z
  have u' : f.cross e y = (s.value D').val := z
  have c : D.gal (s.value D).val = D.gal y := by
    rw [← f.cross_gal l y,u',projection,projection]
  refine Finset.sum_congr rfl fun j _ => congrArg₂ (· * ·) (branch_weight c ψ j) ?_
  have h := congrFun (congrFun (m s t) j) 1
  simpa only [sheetTable,Twisted.branch,comp_apply,g,pow_one,map_mul,map_inv,inv_inv,u'] using h

include l in
theorem one_side (o : IsOpenMap f.π) (p : IsOpenMap D.gal)
    (a : CompleteTests D) (b : RationalRead e) (r : UniformLifts u v)
    (x : fieldGroup D i) :
    u.val x = v.val ⟨f.cross e x,(f.cross_field l i _).mpr x.property⟩ := by
  have := finite_sheets D i
  let := Fintype.ofFinite (D.Z ⧸ fieldGroup D i)
  have t := detects (fixing_open i) (γ := galmap D) p (at_field D i)
  have j := detected (x := x.val) (f := extendZero u - extendZero v ∘ f.cross e) (at_field D i) t
    ((continuous_zero u).sub ((continuous_zero v).comp (f.cross e).continuous))
  have y : extendZero u x = (extendZero v ∘ f.cross e) x := by
    apply sub_eq_zero.mp
    refine j ?_ x.property
    intro ψ d z
    have g := congrFun (f.transferred l o a b r d) z
    simp only [total] at g
    simp only [total,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,g,sub_self]
  exact (zero_on u x).symm.trans (y.trans
    (zero_on v ⟨_,(f.cross_field l i _).mpr x.property⟩))

end Map
end Reduction
end ReturnComparison.Gaussian
