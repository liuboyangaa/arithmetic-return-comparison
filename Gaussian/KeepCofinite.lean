import Gaussian.CancelKernel

/-! The specified cofinite tests are functorial under independent changes
of the two compact group models. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations Function Subgroup GeneralLinearForms.Unique Filter
namespace CentralKernel
variable {G H Γ I : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Group Γ] [TopologicalSpace Γ]
    {N : Subgroup G} {M : Subgroup H}
    {F : I → G → Prop} {F' : I → H → Prop} {γ : G →ₜ* Γ} {δ : H →ₜ* Γ}

variable {P Q : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {B : I → P → Prop} {B' : I → Q → Prop}

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup P] [IsTopologicalGroup Q] in
theorem push_keeps {e : G ≃ₜ* H} {e' : P ≃ₜ* Q}
    (a : G ≃ₜ* P) (b : H ≃ₜ* Q) (l : ∀ v x, B v (a x) ↔ F v x)
    (r : ∀ v y, B' v (b y) ↔ F' v y) (w : ∀ x, e' (a x) = b (e x))
    (k : Keeps F F' (fun x y => e x = y)) : Keeps B B' (fun x y => e' x = y) := by
  intro T _ _ _ _ π
  filter_upwards [k T (π.comp ⟨b.toMonoidHom,b.continuous⟩)] with v h
  rintro u z _ m n rfl
  obtain ⟨x,rfl⟩ := a.surjective u
  obtain ⟨y,rfl⟩ := b.surjective z
  obtain ⟨g,t⟩ := h x y _ ((l _ _).mp m) ((r _ _).mp n) rfl
  refine ⟨b g,?_⟩
  rw [w]
  change π (b (e x)) = π (b (g * y * g⁻¹)) at t
  rw [t]
  simp only [map_mul,map_inv]

end CentralKernel
end ReturnComparison.Gaussian
