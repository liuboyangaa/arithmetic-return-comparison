import Gaussian.OpenImages
import Gaussian.OriginalLift

/-! Hilbert's character condition for a single compact group suffices
for all its open subgroups and all compact groups isomorphic to it. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace OpenGroups
open GeneralLinearForms.Unique GaussianFoundations Subgroup Function
open scoped Classical Topology

variable {K G : Cpt}

theorem pull_hilbert (f : K →ₜ* G) (i : Injective f) (t : IsOpenMap f)
    (h : Hilbert G) : Hilbert K := by
  intro V g p η o n m a b c
  let U := V.map f.toMonoidHom
  obtain ⟨e,l⟩ := sub_image f i V
  have w : f g ∉ U := by
    rintro ⟨u,v,r⟩
    exact m (i r ▸ v)
  have r : (f g)^p ∈ U := ⟨_,b,map_pow f _ _⟩
  let χ := η.comp (e.symm : U →ₜ* V)
  have χe (v : V) : χ (e v) = η v :=
    congrArg η (e.symm_apply_apply _)
  have y : ∀ v x : U, x.1 = (f g * v.1)^p → χ x = 1 := by
    intro v x
    obtain ⟨v,rfl⟩ := e.surjective v
    obtain ⟨x,rfl⟩ := e.surjective x
    intro j
    rw [χe]
    apply c v x
    apply i
    rw [← l,j,l,map_pow,map_mul]
  obtain ⟨ψ,d⟩ := h U (f g) p χ (t _ o) (normal_image f n) w a r y
  refine ⟨ψ.comp (e : V →ₜ* U),fun v x j => (χe v).symm.trans (d (e v) (e x) ?_)⟩
  rw [l,l,j,map_mul,map_mul,map_inv]

theorem open_hilbert (h : Hilbert G) {U : Subgroup G} (o : IsOpen (U : Set G)) :
    Hilbert (G.sub U (U.isClosed_of_isOpen o)) :=
  pull_hilbert ⟨U.subtype,continuous_subtype_val⟩ Subtype.val_injective o.isOpenMap_subtype_val h

theorem hilbert_of_isogeny {Γ : Type} [Group Γ] [TopologicalSpace Γ] {I : Type}
    {F : I → K → Prop} {E : I → G → Prop} {γ : K →ₜ* Γ} {δ : G →ₜ* Γ}
    (h : Hilbert K) (j : Isogenous F E γ δ) (s : CentralKernel.Separated (Der G)) :
    Hilbert G := by
  obtain ⟨e,_,_⟩ := CentralKernel.lift j s
  exact pull_hilbert (e.symm : G →ₜ* K) e.symm.injective
    e.symm.toHomeomorph.isOpenMap h

end OpenGroups

end ReturnComparison.Gaussian
