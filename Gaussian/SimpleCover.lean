import Gaussian.OpenGroupInputs
import Gaussian.CentralTest

/-! For each maximal proper closed normal subgroup M of a perfect
compact group K, K / cl[K,M] has simple adjoint group. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace CentralKernel
open GeneralLinearForms.Unique GeneralLinearForms.Unique.FactorP GaussianFoundations Function Subgroup
open scoped commutatorElement Classical Topology
variable {K H : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [Group H] [TopologicalSpace H] [T2Space H] {m : Subgroup K}

omit [IsTopologicalGroup K] in
theorem simple_cover (p : IsTopologicallyPerfect K) (l : FactorP.Top m)
    (f : K →ₜ* H) (q : Surjective f) (r : ∀ x ∈ m, f x = 1)
    (b : ∃ x, f x ≠ 1) : Lie.IsSimple H := by
  refine ⟨?_,fun N _ c => ?_⟩
  · by_contra! a
    have y := p f.toMonoidHom.ker (isClosed_continuousHomKer f)
      (fun u v => by
        rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
        exact a _ _)
    obtain ⟨x,s⟩ := b
    exact s (show x ∈ f.toMonoidHom.ker from y ▸ mem_top x)
  · have k : m ≤ N.comap f.toMonoidHom := by
      intro x h
      change f x ∈ N
      rw [r x h]
      exact N.one_mem
    rcases l.max _ inferInstance (c.preimage f.continuous) k with a | a
    · left
      apply bot_unique
      intro y t
      obtain ⟨x,rfl⟩ := q y
      rw [mem_bot]
      exact r _ (a.le t)
    · right
      apply top_unique
      intro y _
      obtain ⟨x,rfl⟩ := q y
      exact a.ge (mem_top x)

theorem simple_factor {K : Cpt} {m : Subgroup K} (p : IsTopologicallyPerfect K) (l : FactorP.Top m)
    [m.Normal] :
    Lie.IsSimple ((K ⧸ ClosedCommutatorWith m) ⧸ Subgroup.center _) := by
  let N := ClosedCommutatorWith m
  have h : IsClosed (N : Set K) := isClosed_topologicalClosure _
  let ρ : K →ₜ* K ⧸ N := proj _
  let f : K →ₜ* (K ⧸ N) ⧸ Subgroup.center _ := (proj _).comp ρ
  have u : Surjective ρ := QuotientGroup.mk'_surjective _
  refine simple_cover p l f ((QuotientGroup.mk'_surjective (Subgroup.center (K ⧸ N))).comp u)
    (fun x a => (QuotientGroup.eq_one_iff (N := Subgroup.center (K ⧸ N)) (ρ x)).mpr (FactorP.central (K := K) (m := m) a)) ?_
  by_contra! e
  have k : N ≤ m := topologicalClosure_minimal _
    (commutator_le_right _ _) l.closed
  apply l.ne
  apply p m l.closed
  intro x y
  have d : ρ y ∈ Subgroup.center (K ⧸ N) := (QuotientGroup.eq_one_iff (N := Subgroup.center (K ⧸ N)) (ρ y)).mp (e y)
  apply k
  apply (QuotientGroup.eq_one_iff _ (N := N)).mp
  change ρ ⁅x,y⁆ = 1
  rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
  exact mem_center_iff.mp d _

end CentralKernel

end ReturnComparison.Gaussian
