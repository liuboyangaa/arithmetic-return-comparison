import Gaussian.WreathConjugacy
import Mathlib.Topology.Algebra.ClopenNhdofOne

noncomputable section
namespace ReturnComparison.Gaussian
namespace WreathRigidity
open Function Set
open scoped Classical
variable {A Γ Q : Type} [Group A] [Group Γ] [Group Q] {π : Γ →* Q}
    {c : Γ → Q → ZMod 5} {f g : A →* Γ}

variable [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
    [TotallyDisconnectedSpace Γ]

def HasMarkers (Γ : Type) [Group Γ] [TopologicalSpace Γ] : Prop :=
  ∀ V : OpenNormalSubgroup Γ, ∃ c, Marker (QuotientGroup.mk' V.toSubgroup) c

theorem simultaneous (k : HasMarkers Γ) (a : Surjective f) (e : ∀ x, IsConj (f x) (g x)) :
    ∃ y : Γ, ∀ x, y * f x * y⁻¹ = g x := by
  let D (y : Γ) (x : A) := y * f x * y⁻¹ * (g x)⁻¹
  let C (V : OpenNormalSubgroup Γ) := {y : Γ | ∀ x, D y x ∈ V}
  have l (V : OpenNormalSubgroup Γ) : IsClosed (C V) := by
    simp only [C,ofPred_forall]
    refine isClosed_iInter fun x => V.toOpenSubgroup.isClosed.preimage
      (show Continuous (fun y => D y x) from ?_)
    unfold D
    fun_prop
  have n (V : OpenNormalSubgroup Γ) : (C V).Nonempty := by
    obtain ⟨_,j⟩ := k V
    obtain ⟨y,h⟩ := single_quotient j a e
    refine ⟨y,fun x => ?_⟩
    apply (QuotientGroup.eq_one_iff _).mp
    change (QuotientGroup.mk' V.toSubgroup) (y * f x * y⁻¹ * (g x)⁻¹) = 1
    rw [map_mul,map_inv,h,mul_inv_cancel]
  have b : Directed (· ⊇ ·) C :=
    fun U V => ⟨U ⊓ V,fun _ h x => (h x).1,fun _ h x => (h x).2⟩
  obtain ⟨U,_⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (G := Γ) isOpen_univ (mem_univ _)
  have : Nonempty (OpenNormalSubgroup Γ) := ⟨U⟩
  obtain ⟨y,r⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    C b n (fun V => (l V).isCompact) l
  refine ⟨y,fun x => mul_inv_eq_one.mp ?_⟩
  change D y x = 1
  by_contra h
  obtain ⟨V,m⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (G := Γ) (isOpen_compl_singleton (x := D y x)) (Ne.symm h)
  exact m (mem_iInter.mp r V x) rfl

end WreathRigidity
end ReturnComparison.Gaussian
