import Gaussian.CyclicPullback

noncomputable section
namespace ReturnComparison.Gaussian
namespace CyclicLift
open GeneralLinearForms.Unique GaussianFoundations Function Set Filter Topology
open LocalLanglandsTheory NumberField
open Parameters Spectrum WeilDescent WeilDescent.Native Twisted
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
    {D D' : LocalLanglandsTheory.Datum} {A B : Cpt}
    (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
    {Z Z' : Type} [Group Z] [Group Z'] {H : Subgroup Z} {H' : Subgroup Z'}
    {V : Subgroup GQ} {γ : Z →* GQ} {δ : Z' →* GQ}

variable {ψ : GQ → ℂ}
  {u : positive (fieldGroup D i)} {v : positive (fieldGroup D' i)}
  [Fintype (D.Z ⧸ fieldGroup D i)] [Fintype (D'.Z ⧸ fieldGroup D' i)]

variable {R : A → B → Prop}

theorem match_pulled (k : Strong S.γ T.γ R) {f : D.Z → ℂ}
    (p : ∀ x y, LinkedAt S T R x y → f x = extendZero v y)
    (a : Line (fixing i) ψ) {x : D.Z} {y : D'.Z} (r : LinkedAt S T R x y) :
    total (fieldGroup D i) (galmap D) ψ f x =
    total (fieldGroup D' i) (galmap D') ψ (extendZero v) y := by
  obtain ⟨e,t,d,q⟩ := index_pair (γ := D.gal) (δ := D'.gal)
    (at_field D i) (at_field D' i) D.onto D'.onto
  exact reindex e t d q a (linked_gal S T k r) (fun j => p _ _ (linked_conj S T k r _ _ (d j)))

omit [Fintype (D.Z ⧸ fieldGroup D i)] [Fintype (D'.Z ⧸ fieldGroup D' i)] in
theorem label_at (h : CompleteTests D) (l : CompleteTests D') {e : Matching D D' baseQ}
    (a : Parameters.Preserves e) (r : tables S ⊆ tables T)
    (k : Strong S.γ T.γ R) (j : ∀ x y, R x y → Rel S.frobenius T.frobenius x y)
    (b : UniformLifts u v) {x : D.Z} {y : D'.Z} (m : LinkedAt S T R x y) :
    extendZero u x = extendZero v y := by
  have := finite_sheets D i
  have := finite_sheets D' i
  let := Fintype.ofFinite (D.Z ⧸ fieldGroup D i)
  let := Fintype.ofFinite (D'.Z ⧸ fieldGroup D' i)
  have p : x ∈ fieldGroup D i ↔ y ∈ fieldGroup D' i := by
    rw [at_field,at_field,show galmap D x = galmap D' y from linked_gal S T k m]
  by_cases z : x ∈ fieldGroup D i
  · obtain ⟨f,c,d⟩ := pulled_value S T k v
    rw [← d x y m]
    have q := detects (fixing_open i) (γ := galmap D) S.open_map (at_field D i)
    apply sub_eq_zero.mp
    refine detected (f := extendZero u - f) (at_field D i) q ((continuous_zero u).sub c) ?_ z
    intro χ hχ w
    obtain ⟨w',g⟩ := linked_onto S T k w
    have t := (sum_link S T h l a r j b hχ g).trans (match_pulled S T k d hχ g).symm
    unfold total at t
    simp only [total,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,t,sub_self]
  · rw [zero_off u _ z,zero_off v _ (mt p.mpr z)]

end CyclicLift
end ReturnComparison.Gaussian
