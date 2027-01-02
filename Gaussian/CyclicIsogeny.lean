import Gaussian.CyclicAdapted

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

variable [(N G).Normal] [(N H).Normal]

theorem joint_adapted (w : Same F F' γ δ) (t : Types G) (p : Hilbert G) :
    ∃ e, Covered F F' γ δ e ∧ Adapted F F' γ δ (N G) (N H) e := by
  obtain ⟨S,Φ,b,k,a⟩ := w.aligned
  have c := s_s (s_cliff s_char)
  have d := s_cut (s_dual s_char) (s_piece c) s_cor
  have e₁ := (centres.2 G).1
  have e₂ := (centres.2 G).2.1
  obtain ⟨X,x,r⟩ := s_abel centres G t
  obtain ⟨Y,y,l⟩ := flat_theory G p
  have step := d G H Γ γ δ S k Φ a
  obtain ⟨A,z⟩ := (c G H Γ γ δ S k Φ a).1
  obtain ⟨B,j⟩ := step A _ X z x
  obtain ⟨C,m⟩ := step B _ Y (r ▸ j) y
  rw [l] at m
  obtain ⟨e,u⟩ := joint k a (Q := C) m b
  exact ⟨e,u,adapted u w.classes (fun _ i => (CyclicP.identityComponent_eq_ker k.2.1).le i.1.1.1)⟩

end CyclicLift
end ReturnComparison.Gaussian
