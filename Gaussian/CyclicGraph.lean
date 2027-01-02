import Gaussian.CyclicProjection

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



theorem graph_on (k : IsClosed (C : Set (G × H))) (r : ∃ p ∈ C, γ p.1 = σ)
    (l : ∀ p ∈ C, γ p.1 = δ p.2) (t : ∀ z : componentMapKernel γ, (z.val,(f z).val) ∈ C)
    (o : ∀ p ∈ C, p.1 = 1 ↔ p.2 = 1) :
    ∃ w : pre γ (cyclic σ) ≃ₜ* pre δ (cyclic σ),
      ∀ x y, w x = y ↔ (x.val,y.val) ∈ C := by
  let U := cyclic σ
  let R := C ⊓ (pre γ U).prod (pre δ U)
  have u : IsClosed (U : Set Γ) := isClosed_closure
  have m : IsClosed (R : Set (G × H)) := k.inter
    ((u.preimage γ.continuous).prod (u.preimage δ.continuous))
  have : CompactSpace R := isCompact_iff_compactSpace.mp m.isCompact
  let a : R →ₜ* pre γ U :=
    ⟨MonoidHom.mk' (fun z => ⟨z.val.1,z.2.2.1⟩) (fun _ _ => rfl),
      (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩
  let b : R →ₜ* pre δ U :=
    ⟨MonoidHom.mk' (fun z => ⟨z.val.2,z.2.2.2⟩) (fun _ _ => rfl),
      (continuous_snd.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨d,e⟩ := both k r l t
  have s : Surjective a := by
    intro x
    obtain ⟨y,p⟩ := d x
    have q : δ y ∈ U := (show γ x.val = δ y from l _ p) ▸ (show γ x.val ∈ U from x.2)
    exact ⟨⟨(x.val,y),p,x.2,q⟩,rfl⟩
  have v : Surjective b := by
    intro y
    obtain ⟨x,p⟩ := e y
    have q : γ x ∈ U := (show γ x = δ y.val from l _ p).symm ▸ (show δ y.val ∈ U from y.2)
    exact ⟨⟨(x,y.val),p,q,y.2⟩,rfl⟩
  obtain ⟨w,j⟩ := LieP.goursat a b s v (fun z => ⟨fun h => Subtype.ext
    ((o _ z.2.1).mp (congrArg Subtype.val h)), fun h => Subtype.ext
    ((o _ z.2.1).mpr (congrArg Subtype.val h))⟩)
  refine ⟨w,fun x y => ⟨?_,fun h => j ⟨(x.val,y.val),h,x.2,y.2⟩⟩⟩
  obtain ⟨z,rfl⟩ := s x
  rintro rfl
  rw [j]
  exact z.2.1

end CyclicLift
end ReturnComparison.Gaussian
