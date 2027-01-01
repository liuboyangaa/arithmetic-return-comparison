import Gaussian.FieldLabels

/-! Detect compact conjugacy on one field by centered irreducibles.
The label preservation condition only needs to hold in one direction
for each map. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GeneralLinearForms.Unique (Cpt Der Hilbert pre IsOpenNormal)
open GaussianFoundations
open GaussianFoundations.Motives (GalQ)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open LocalLanglandsTheory NumberField Function
open Parameters Realization OpenGroups
variable {W : Candidate} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
    {D D' : LocalLanglandsTheory.Datum} {A B : Cpt}
    (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
    {φ : D.Z →ₜ* W.W} {φ' : D'.Z →ₜ* W.W}

open GaussianFoundations.Zeros (URep)
open scoped Classical

variable {e v : fieldGroup D i ≃ₜ* fieldGroup D' i}
    {f : D.Z ≃ₜ* D'.Z}

theorem field_classes (h : D.Laws i) (k : D'.Laws i)
    (m : FieldLabels T e) (n : FieldLabels T v) (z : fieldGroup D i) :
    IsConj (atCompact T i (e z)) (atCompact T i (v z)) := by
  apply compact_classes
  intro ρ r
  obtain ⟨Y,b⟩ := k.aut _ _ (local_rep T ρ)
  obtain ⟨σ,s,j⟩ := m ρ r Y b
  obtain ⟨τ,t,u⟩ := n ρ r Y b
  have p := h.unique _ _ _ _ s.2.1 t.2.1 (s.2.2.mono fun a l => by
    obtain ⟨x,d,c⟩ := l
    exact ⟨x,c,h.good _ _ _ t a x d⟩) z.val z.2
  rw [local_trace,local_trace,← j,← u]
  exact p

theorem field_labels_of_global (h : Correspondence D i) (k : Correspondence D' i)
    (q : RationalComparison D D' f) (j : ∀ z, (e z).val = f z.val) :
    FieldLabels T e := by
  intro ρ _ Y m
  refine ⟨_,(q.same_attached h k).mp m,fun z => ?_⟩
  rw [comp_apply,← j, local_val]

def restrictTo (f : D.Z ≃ₜ* D'.Z) (p : ∀ z, D'.gal (f z) = D.gal z)
    (i : K →+* Qb) : fieldGroup D i ≃ₜ* fieldGroup D' i :=
  ContinuousMulEquiv.mk' (Homeomorph.mk
    { toFun := fun z => ⟨f z, (Parameters.lies_iff p i z).mpr z.2⟩
      invFun := fun y => ⟨f.symm y, (Parameters.lies_iff p i _).mp
        (by rw [f.apply_symm_apply];exact y.2)⟩
      left_inv := fun z => Subtype.ext (f.symm_apply_apply _)
      right_inv := fun y => Subtype.ext (f.apply_symm_apply _) }
    ((f.continuous.comp continuous_subtype_val).subtype_mk _)
    ((f.symm.continuous.comp continuous_subtype_val).subtype_mk _))
    (fun x y => Subtype.ext (map_mul f x.1 y.1))

end WeilDescent

end ReturnComparison.Gaussian
