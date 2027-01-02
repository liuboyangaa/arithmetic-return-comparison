import Gaussian.CyclicGraph

noncomputable section
namespace ReturnComparison.Gaussian
namespace CyclicLift
open GeneralLinearForms.Unique GaussianFoundations Function Subgroup
open GeneralLinearForms.Unique.FullP GeneralLinearForms.Unique.CosetP
open GeneralLinearForms.Unique.CharacterStabilisers
open OpenGroups
open scoped Classical
variable {I : Type} {G H Γ : Cpt}
    {γ : G →ₜ* Γ} {δ : H →ₜ* Γ} {S : G → H → Prop}
    {Φ Q : Subgroup (G × H)} {F : I → G → Prop} {F' : I → H → Prop}


variable {C : Subgroup (G × H)} {σ : Γ}
  {f : componentMapKernel γ ≃ₜ* componentMapKernel δ}



def Family {A B : Type} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
    (π : A →ₜ* Γ) (ρ : B →ₜ* Γ) (R : A → B → Prop) : Prop :=
  ∃ b : componentMapKernel π ≃ₜ* componentMapKernel ρ, ∀ σ : Γ,
    ∃ w : pre π (cyclic σ) ≃ₜ* pre ρ (cyclic σ),
      (∀ x, π x.val = ρ (w x).val ∧ R x.val (w x).val) ∧
      (∀ (x : pre π (cyclic σ)) (z : componentMapKernel π), x.val = z.val → (w x).val = (b z).val)

variable [(N G).Normal] [(N H).Normal]
    {e : G ⧸ N G ≃ₜ* H ⧸ N H}

def test (S : G → H → Prop)
    (e : G ⧸ N G ≃ₜ* H ⧸ N H) (x : G) (y : H) : Prop :=
  S x y ∧ e (QuotientGroup.mk x) = QuotientGroup.mk y

def Traced (F : I → G → Prop) (F' : I → H → Prop) (γ : G →ₜ* Γ) (δ : H →ₜ* Γ)
    (e : G ⧸ N G ≃ₜ* H ⧸ N H) : Prop :=
  ∃ S, Strong γ δ S ∧ (∀ x y, S x y → Rel F F' x y) ∧ Family (Γ := Γ) γ δ (test S e)

theorem on_cyclic (o : Surjective γ) (a : Covered F F' γ δ e) :
    Traced (Γ := Γ) F F' γ δ e := by
  obtain ⟨R,r,h,b,k⟩ := a
  refine ⟨R,r,h,b,fun u => ?_⟩
  obtain ⟨x,rfl⟩ := o u
  obtain ⟨C,c,⟨y,l⟩,p,d⟩ := k x
  obtain ⟨w,j⟩ := graph_on c (σ := γ x) ⟨(x,y),l,rfl⟩ (fun z m => (d z m).1)
    p (fun z m => (d z m).2.1)
  refine ⟨w,fun z => ?_,fun v z h => ?_⟩
  · have m := d _ ((j z _).mp rfl)
    exact ⟨m.1,m.2.2⟩
  · have t : (b z).val ∈ pre δ (cyclic (γ x)) := by
      change δ (b z).val ∈ cyclic (γ x)
      rw [show δ (b z).val = 1 from (b z).2]
      exact one_mem _
    exact congrArg Subtype.val ((j v ⟨_,t⟩).mpr (h.symm ▸ p z))

end CyclicLift
end ReturnComparison.Gaussian
