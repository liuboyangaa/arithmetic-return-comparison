import Gaussian.SimpleCover
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.ProjectiveLifting

/-! The intersection of the maximal closed normal subgroups of a
compact connected perfect group is central. The argument uses
the projective images of irreducible representations. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace CentralKernel
open GeneralLinearForms.Unique GeneralLinearForms.Unique.FactorP GaussianFoundations Function Subgroup
open scoped commutatorElement Classical Topology
variable {K H : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [Group H] [TopologicalSpace H] [T2Space H] {m : Subgroup K}

open Matrix
open ModelCorollaries.Statement (Rep)
open Lie LiftsP
attribute [local instance] ModelCorollaries.Statement.compactSpace_unitary

variable {G : Cpt} [ConnectedSpace G]

theorem radical_projective (p : IsTopologicallyPerfect G)
    {x : G} (k : ∀ m, FactorP.Top m → x ∈ m)
    {d : ℕ} (τ : Rep G d) (i : IrrOn Set.univ τ) :
    τ x ∈ Subgroup.center (unitaryGroup (Fin d) ℂ) := by
  let f : G →ₜ* ProjectiveUnitaryGroup d := (proj _).comp τ
  let L := f.toMonoidHom.range
  have : CompactSpace L := isCompact_iff_compactSpace.mp (isCompact_range f.continuous)
  have : ConnectedSpace L := isConnected_iff_connectedSpace.mp (isConnected_range f.continuous)
  have z : Subgroup.center L = ⊥ := by
    apply bot_unique
    rintro ⟨_,y,rfl⟩ m
    obtain ⟨c,a⟩ := i.2 (τ y).1 fun b _ =>
      congrArg Subtype.val (LiftsP.comm p τ (τ y)
        (fun u => (congrArg Subtype.val (mem_center_iff.mp m ⟨_,u,rfl⟩)).symm) b).eq
    apply Subgroup.mem_bot.mpr
    apply Subtype.ext
    exact (QuotientGroup.eq_one_iff (τ y)).mpr (mem_center_iff.mpr
      fun u => Subtype.ext (by simp [a]))
  obtain ⟨ι,_,S,⟨e⟩⟩ := exists_prod_simple (G := L) z
  let u : G →ₜ* L := ⟨f.toMonoidHom.rangeRestrict,f.continuous.subtype_mk _⟩
  let F : G →ₜ* ∀ j, (S j).G :=
    ⟨(e : L →* _).comp u.toMonoidHom,e.continuous.comp u.continuous⟩
  have t : u x = 1 := by
    apply e.injective
    rw [map_one]
    funext j
    let q : G →ₜ* (S j).G :=
      ⟨(Pi.evalMonoidHom _ j).comp F.toMonoidHom,
        (continuous_apply j).comp F.continuous⟩
    have a : Surjective q := (surjective_eval j).comp
      (e.surjective.comp f.toMonoidHom.rangeRestrict_surjective)
    exact k _ (top_ker (S j).simple q a)
  exact (QuotientGroup.eq_one_iff (τ x)).mp (congrArg Subtype.val t)

theorem radical_central (p : IsTopologicallyPerfect G)
    {x : G} (k : ∀ m, FactorP.Top m → x ∈ m) : x ∈ Subgroup.center G := by
  apply mem_center_iff.mpr
  intro y
  apply commutatorElement_eq_one_iff_mul_comm.mp
  apply isConj_one_left.mp
  apply (s_char G).2.2.1
  intro f c
  replace c := ((s_char G).1 f).mp c
  induction c using AddSubmonoid.closure_induction with
  | mem _ h =>
    obtain ⟨d,τ,i,rfl⟩ := h
    have a : τ ⁅y,x⁆ = 1 := by
      rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
      exact mem_center_iff.mp (radical_projective p k τ i) _
    rw [tr,tr,a,map_one]
  | zero => rfl
  | add _ _ _ _ a b => rw [Pi.add_apply,Pi.add_apply,a,b]

end CentralKernel

end ReturnComparison.Gaussian
