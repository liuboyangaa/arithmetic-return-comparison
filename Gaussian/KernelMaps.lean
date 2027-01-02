import Gaussian.IntrinsicDefect
noncomputable section
namespace ReturnComparison.Gaussian
namespace Reduction
open GaussianFoundations Function Set
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open CentralKernel (Separated)
open scoped Classical
variable {W : Candidate}
  {G H T : Type} [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H] [Group T] [TopologicalSpace T]
  {φ : G →ₜ* W.W} {ψ : H →ₜ* W.W}

theorem invisible_closed (G : Type) [Group G] [TopologicalSpace G] :
    IsClosed (CentralKernel.invisible G : Set G) := by
  apply isClosed_of_closure_subset
  intro x p T _ _ _ _ f u l
  exact closure_minimal (s := (CentralKernel.invisible G : Set G))
    (t := {y | f y = 1}) (fun _ h => h _ f u l) (isClosed_eq f.continuous continuous_const) p

theorem defect_closed (φ : G →ₜ* W.W) : IsClosed (defect φ : Set G) := by
  have k : IsClosed (φ.toMonoidHom.ker : Set G) := isClosed_eq φ.continuous continuous_const
  exact k.isClosedEmbedding_subtypeVal.isClosedMap _ (invisible_closed _)

variable (q : G →ₜ* H) (l : ∀ x, ψ (q x) = φ x)

def onKernel (l : ∀ x, ψ (q x) = φ x) : φ.toMonoidHom.ker →ₜ* ψ.toMonoidHom.ker where
  toFun z := ⟨q z,(l z).trans z.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  continuous_toFun := (q.continuous.comp continuous_subtype_val).subtype_mk _

theorem onKernel_onto (s : Surjective q) : Surjective (onKernel q l) := by
  rintro ⟨y,h⟩
  obtain ⟨x,rfl⟩ := s y
  exact ⟨⟨x,(l x).symm.trans h⟩,rfl⟩

theorem onKernel_open (p : IsOpenMap q) : IsOpenMap (onKernel q l) := by
  intro U h
  obtain ⟨V,b,rfl⟩ := isOpen_induced_iff.mp h
  have r : onKernel q l '' (Subtype.val ⁻¹' V) =
      Subtype.val ⁻¹' (q '' V) := by
    ext z
    constructor
    · rintro ⟨x,a,rfl⟩
      exact ⟨_,a,rfl⟩
    · rintro ⟨x,a,t⟩
      have k : φ x = 1 := (l x).symm.trans ((congrArg ψ t).trans z.2)
      exact ⟨⟨x,k⟩,a,Subtype.ext t⟩
  rw [r]
  exact (p _ b).preimage continuous_subtype_val

end Reduction
end ReturnComparison.Gaussian
