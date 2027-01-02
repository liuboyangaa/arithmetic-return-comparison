import Gaussian.CyclicPieces

noncomputable section
namespace ReturnComparison.Gaussian
namespace CyclicLift
open GeneralLinearForms.Unique GaussianFoundations Function Subgroup
open GeneralLinearForms.Unique.FullP GeneralLinearForms.Unique.CosetP
open GeneralLinearForms.Unique.CharacterStabilisers
open OpenGroups
open scoped Classical
variable {I : Type} {G H Γ : Cpt} [TotallyDisconnectedSpace Γ]
    {γ : G →ₜ* Γ} {δ : H →ₜ* Γ} {S : G → H → Prop}
    {Φ Q : Subgroup (G × H)} {F : I → G → Prop} {F' : I → H → Prop}

open GeneralLinearForms.Unique.SameP
variable [(N G).Normal] [(N H).Normal]

def Covered (F : I → G → Prop) (F' : I → H → Prop)
    (γ : G →ₜ* Γ) (δ : H →ₜ* Γ)
    (e : G ⧸ N G ≃ₜ* H ⧸ N H) : Prop :=
  ∃ S : G → H → Prop, Strong γ δ S ∧ (∀ x y, S x y → Rel F F' x y) ∧
  ∃ f : componentMapKernel γ ≃ₜ* componentMapKernel δ,
    ∀ x : G, ∃ C : Subgroup (G × H), IsClosed (C : Set (G × H)) ∧
      (∃ y, (x,y) ∈ C) ∧ (∀ z : componentMapKernel γ, (z.val,(f z).val) ∈ C) ∧
      ∀ p ∈ C, γ p.1 = δ p.2 ∧ (p.1 = 1 ↔ p.2 = 1) ∧
        S p.1 p.2 ∧ e (QuotientGroup.mk p.1) = QuotientGroup.mk p.2

theorem joint (k : Strong γ δ S) (a : Aligned γ δ S Φ)
    (u : Upto S Φ Q (N G)) (b : ∀ x y, S x y → Rel F F' x y) :
    ∃ e, Covered F F' γ δ e := by
  obtain ⟨e,d⟩ := synchronized k a u
  obtain ⟨f,r⟩ := a.1.2
  refine ⟨e,S,k,b,f,fun x => ?_⟩
  obtain ⟨C,c,j,l,t,m⟩ := piece k a u x
  refine ⟨C,c,m,fun z => j ((r _).mpr ⟨z,rfl⟩),fun p w => ?_⟩
  have y := t _ w
  exact ⟨k.2.2.1.same _ _ y,(s_full s_char G H Γ γ δ S k).1 _ _ y,y,d p (l w)⟩

omit [TotallyDisconnectedSpace Γ] in
theorem adapted {e : G ⧸ N G ≃ₜ* H ⧸ N H}
    (k : Covered F F' γ δ e) (r : SameClasses F F') (l : N H ≤ componentMapKernel δ) :
    Adapted F F' γ δ (N G) (N H) e := by
  have p (x) : ∃ y, γ x = δ y ∧ Rel F F' x y ∧ e (QuotientGroup.mk x) = QuotientGroup.mk y := by
    obtain ⟨R,_,v,_,b⟩ := k
    obtain ⟨_,_,⟨y,t⟩,_,d⟩ := b x
    have b := d _ t
    exact ⟨y,b.1,v _ _ b.2.2.1,b.2.2.2⟩
  constructor
  · intro x y h
    obtain ⟨z,c,_,f⟩ := p x
    exact c.trans (congrArg (desc (N H) δ l) (f.symm.trans h))
  · intro B _ _ _ _ π
    filter_upwards [r.2.2 B (π.comp (proj _))] with i a
    rintro _ _ _ ⟨x,t,rfl⟩ ⟨y,u,rfl⟩ rfl
    obtain ⟨z,_,s,j⟩ := p x
    obtain ⟨w,f⟩ := a _ _ _ t u s
    exact ⟨w,j ▸ f⟩

end CyclicLift
end ReturnComparison.Gaussian
