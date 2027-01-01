import Gaussian.AdjointCut
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.Statement

/-! Test the original central isogeny kernel by the projections of
the derived group alone. No choice of a presentation of G is used. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations Function Subgroup GeneralLinearForms.Unique
namespace CentralKernel
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] {K : Subgroup G}
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
variable {J : Type} [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [T2Space J]

theorem test (φ : Der G →ₜ* H) (u : Surjective φ)
    (s : Lie.IsSimple (H ⧸ Subgroup.center H)) :
    CentralIsogenyKernel G ≤ cut φ := by
  have a : Surjective (adjoint φ) :=
    (QuotientGroup.mk'_surjective _).comp u
  have k : IsClosed (Der G : Set G) := isClosed_topologicalClosure _
  have m : cut (adjoint φ) ∈ Mx G := maximal_cut k s a
  refine le_trans inf_le_right ?_
  refine le_trans (iInf₂_le (cut (adjoint φ)) m) ?_
  exact vanish k φ

def Separated (D : Type) [Group D] [TopologicalSpace D] : Prop :=
  ∀ x : D, x ≠ 1 → ∃ (T : Type) (_ : Group T) (_ : TopologicalSpace T)
    (_ : IsTopologicalGroup T) (_ : T2Space T) (φ : D →ₜ* T),
    Surjective φ ∧ Lie.IsSimple (T ⧸ Subgroup.center T) ∧ φ x ≠ 1

theorem kernel_bot (h : Separated (Der G)) : CentralIsogenyKernel G = ⊥ := by
  apply bot_unique
  intro x hx
  rw [Subgroup.mem_bot]
  let y : Der G := ⟨x,hx.1.2⟩
  by_contra k
  obtain ⟨T,_,_,_,_,φ,u,s,r⟩ := h y fun t => k (congrArg Subtype.val t)
  exact r ((cut_mem y).mp (test φ u s hx))

end CentralKernel
end ReturnComparison.Gaussian
