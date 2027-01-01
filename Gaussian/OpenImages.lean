import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.Steps
import Gaussian.OpenDerived

/-! Explicitly transport characters of any subgroup under an embedding
of compact groups. This also handles the two nested subgroup types. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace OpenGroups
open GeneralLinearForms.Unique GaussianFoundations Subgroup Function
open scoped Classical Topology

variable {K G : Cpt}

theorem sub_image (f : K →ₜ* G) (i : Injective f) (V : Subgroup K) :
    ∃ e : V ≃ₜ* V.map f.toMonoidHom, ∀ v, (e v).1 = f (v : K) := by
  let g := (f.toMonoidHom.comp V.subtype).codRestrict (V.map f.toMonoidHom)
    (fun x => ⟨x,x.2,rfl⟩)
  have b : Bijective g := by
    refine ⟨fun {x y} h => Subtype.ext (i (congrArg
      (fun z : V.map f.toMonoidHom => (z : G)) h)),fun z => ?_⟩
    obtain ⟨x,m,r⟩ := z.property
    exact ⟨⟨x,m⟩,Subtype.ext r⟩
  let e := MulEquiv.ofBijective g b
  have c : Continuous e.symm := by
    apply continuous_induced_rng.mpr
    apply (f.continuous.isClosedEmbedding i).isEmbedding.continuous_iff.mpr
    have t : (f ∘ Subtype.val ∘ e.symm) = Subtype.val :=
      funext fun y => congrArg Subtype.val (e.apply_symm_apply y)
    change Continuous (f ∘ Subtype.val ∘ e.symm)
    rw [t]
    exact continuous_subtype_val
  exact ⟨⟨e,(f.continuous.comp continuous_subtype_val).subtype_mk _,c⟩,fun _ => rfl⟩

theorem normal_image (f : K →ₜ* G) {V : Subgroup K} {g : K} (h : Normalises g V) :
    Normalises (f g) (V.map f.toMonoidHom) := by
  intro a
  constructor
  · rintro ⟨b,m,u⟩
    refine ⟨g⁻¹*b*g,(h _).mp ?_,?_⟩
    · rw [show g * (g⁻¹ * b * g) * g⁻¹ = b by group]
      exact m
    · change f (g⁻¹ * b * g) = a
      change f b = _ at u
      rw [map_mul,map_mul,map_inv,u]
      group
  · rintro ⟨b,m,rfl⟩
    exact ⟨_,(h _).mpr m,by simp⟩

end OpenGroups

end ReturnComparison.Gaussian
