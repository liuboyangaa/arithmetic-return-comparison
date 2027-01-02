import Gaussian.CyclicRelations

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

variable {R : A → B → Prop}

theorem linked_continuous (k : Strong S.γ T.γ R)
    {f : D.Z → ℂ} {g : D'.Z → ℂ} (c : Continuous g)
    (p : ∀ x y, LinkedAt S T R x y → f x = g y) : Continuous f := by
  let P := {x : A × B | R x.1 x.2}
  have : CompactSpace P := isCompact_iff_compactSpace.mp k.2.2.1.closed.isCompact
  let a : P → A := fun z => z.val.1
  have d : Continuous a := continuous_fst.comp continuous_subtype_val
  let i : Time × P → Time × A := Prod.map id a
  have l : IsProperMap i := isProperMap_id.prodMap d.isProperMap
  have j : Surjective i := by
    rintro ⟨t,x⟩
    obtain ⟨b,r⟩ := k.2.2.1.total x
    exact ⟨(t,⟨(x,b),r⟩),rfl⟩
  have q : Topology.IsQuotientMap (S.f.symm ∘ i) :=
    S.f.symm.toHomeomorph.isQuotientMap.comp (l.isClosedMap.isQuotientMap l.continuous j)
  apply q.continuous_iff.mpr
  let b : Time × P → Time × B := fun x => (x.1,x.2.val.2)
  have m : Continuous b := by unfold b; fun_prop
  refine (c.comp (T.f.symm.continuous.comp m)).congr fun z => ?_
  apply Eq.symm
  apply p
  change LinkedAt S T R (S.f.symm (i z)) (T.f.symm (b z))
  rw [LinkedAt,S.f.apply_symm_apply,T.f.apply_symm_apply]
  exact ⟨rfl,z.2.2⟩

theorem pulled_value (k : Strong S.γ T.γ R) (v : positive (fieldGroup D' i)) :
    ∃ f : D.Z → ℂ, Continuous f ∧ ∀ x y, LinkedAt S T R x y → f x = extendZero v y := by
  choose u h using linked_onto S T k
  let f := extendZero v ∘ u
  have a (x y) (r : LinkedAt S T R x y) : f x = extendZero v y := by
    obtain ⟨w,e,b⟩ := linked_unique S T k (h x) r
    have j : w⁻¹ ∈ fieldGroup D' i := by
      apply Subgroup.inv_mem
      rw [at_field,show galmap D' w = 1 from e]
      exact one_mem _
    by_cases l : u x ∈ fieldGroup D' i
    · rw [b]
      simpa [f] using (TwinP.conj (zero_char v) j l).symm
    have t : y ∉ fieldGroup D' i := by
      rw [b,(fieldGroup D' i).mul_mem_cancel_right j,(fieldGroup D' i).mul_mem_cancel_left
        (inv_inv w ▸ (fieldGroup D' i).inv_mem j : w ∈ fieldGroup D' i)]
      exact l
    exact (zero_off v _ l).trans (zero_off v _ t).symm
  exact ⟨f,linked_continuous S T k (continuous_zero v) a,a⟩

end CyclicLift
end ReturnComparison.Gaussian
