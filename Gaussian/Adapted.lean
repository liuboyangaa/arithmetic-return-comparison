import Gaussian.KeepCofinite

/-! A comparison on the original groups with the original order of
quantifiers: for each Lie test, all but finitely many indices. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations Function Subgroup GeneralLinearForms.Unique Filter
namespace CentralKernel
variable {G H Γ I : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Group Γ] [TopologicalSpace Γ]
    {N : Subgroup G} {M : Subgroup H}
    {F : I → G → Prop} {F' : I → H → Prop} {γ : G →ₜ* Γ} {δ : H →ₜ* Γ}

def Preserves (F : I → G → Prop) (F' : I → H → Prop)
    (γ : G →ₜ* Γ) (δ : H →ₜ* Γ) (e : G ≃ₜ* H) : Prop :=
  (∀ x, γ x = δ (e x)) ∧ Keeps F F' (fun x y => e x = y)

variable [N.Normal] [M.Normal] (a : G ≃ₜ* G ⧸ N) (b : H ≃ₜ* H ⧸ M)
  (l : ∀ x, a x = QuotientGroup.mk x) (r : ∀ x, b x = QuotientGroup.mk x)
  {e : G ≃ₜ* H} {q : G ⧸ N ≃ₜ* H ⧸ M}

include l r in
omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem adapted_iff (w : ∀ x, q (a x) = b (e x)) :
    Adapted F F' γ δ N M q ↔ Preserves F F' γ δ e := by
  have d (v : I) (x : G ⧸ N) : F v (a.symm x) ↔ down F N v x := by
    simpa using (down_equiv (F := F) a l v (a.symm x)).symm
  have d' (v : I) (x : H ⧸ M) : F' v (b.symm x) ↔ down F' M v x := by
    simpa using (down_equiv (F := F') b r v (b.symm x)).symm
  constructor
  · rintro ⟨m,k⟩
    refine ⟨fun x => m x (e x) (by rw [← l,← r,w]),push_keeps a.symm b.symm d d' ?_ k⟩
    intro y
    apply b.injective
    rw [b.apply_symm_apply,← w,a.apply_symm_apply]
  · rintro ⟨m,k⟩
    refine ⟨?_,push_keeps a b (down_equiv a l) (down_equiv b r) w k⟩
    intro x y z
    rw [← l,← r,w] at z
    rw [m x,b.injective z]

end CentralKernel
end ReturnComparison.Gaussian
