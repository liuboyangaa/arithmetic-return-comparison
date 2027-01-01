import Gaussian.Subdirect

/-! Descend and ascend the cofinite Lie-quotient tests in the original
Isogenous statement. No trading of the two quantifiers. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations Function Subgroup GeneralLinearForms.Unique Filter
namespace CentralKernel
variable {G H Γ I : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Group Γ] [TopologicalSpace Γ]
    {N : Subgroup G} {M : Subgroup H}
    {F : I → G → Prop} {F' : I → H → Prop} {γ : G →ₜ* Γ} {δ : H →ₜ* Γ}

omit [IsTopologicalGroup G] in
theorem cancel [N.Normal] (h : N = ⊥) :
    ∃ e : G ≃ₜ* G ⧸ N, ∀ x, e x = QuotientGroup.mk x := by
  have i : Injective (QuotientGroup.mk' N) :=
    (MonoidHom.ker_eq_bot_iff _).mp ((QuotientGroup.ker_mk' _).trans h)
  let e := MulEquiv.ofBijective (QuotientGroup.mk' N) ⟨i,QuotientGroup.mk'_surjective _⟩
  refine ⟨⟨e,QuotientGroup.continuous_mk,?_⟩,fun _ => rfl⟩
  rw [(QuotientGroup.isQuotientMap_mk N).continuous_iff]
  exact (show Continuous (e.symm ∘ e) by simpa using (continuous_id : Continuous (id : G → G)))

omit [IsTopologicalGroup G] in
theorem down_equiv [N.Normal] (a : G ≃ₜ* G ⧸ N)
    (l : ∀ x, a x = QuotientGroup.mk x) (v : I) (u : G) :
    down F N v (a u) ↔ F v u := by
  constructor
  · rintro ⟨w,k,e⟩
    rwa [← a.injective ((l w).trans e)]
  exact fun n => ⟨_,n,(l u).symm⟩

end CentralKernel
end ReturnComparison.Gaussian
