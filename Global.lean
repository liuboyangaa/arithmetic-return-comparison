import Comparison
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Topology.Connected.TotallyDisconnected

/-! Descent to the component group, the central ambiguity in a global
isogeny, and the distinction between separate and joint local tests. -/

set_option autoImplicit false
namespace ReturnComparison
open Set Topology Function
open scoped commutatorElement
noncomputable section

variable {A B H : Type} [Group A] [Group B] [Group H]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace H]

/-- In particular, continuous finite permutation representations descend
uniquely. This applies independently to each source with the same B. -/
theorem discrete_descent [DiscreteTopology H] (q : A →* B) (hq : IsQuotientMap q)
    (ker : ∀ x, q x = 1 → x ∈ connectedComponent (1 : A))
    (r : A →ₜ* H) : ∃! s : B →ₜ* H, ∀ a, s (q a) = r a := by
  have same (x y : A) (e : q x = q y) : r x = r y := by
    have hx := ker (y⁻¹*x) (by rw [map_mul, map_inv, e, inv_mul_cancel])
    have h := isPreconnected_connectedComponent.constant r.continuous.continuousOn hx
      mem_connectedComponent
    change r (y⁻¹*x) = r 1 at h
    rwa [map_one, map_mul, map_inv, inv_mul_eq_one, eq_comm] at h
  let s := r ∘ surjInv hq.surjective
  have e (a : A) : s (q a) = r a := same _ _ (surjInv_eq _ _)
  have co : Continuous s := hq.continuous_iff.mpr (by
    rw [show s ∘ q = r from funext e]; exact r.continuous)
  have mul (b c : B) : s (b*c) = s b * s c := by
    obtain ⟨x, rfl⟩ := hq.surjective b
    obtain ⟨y, rfl⟩ := hq.surjective c
    rw [← map_mul, e, map_mul, e, e]
  have one : s 1 = 1 := by simpa using e 1
  refine ⟨⟨⟨⟨s, one⟩, mul⟩, co⟩, e, ?_⟩
  intro t ht
  exact ContinuousMonoidHom.ext (hq.surjective.forall.mpr fun a => (ht a).trans (e a).symm)

/-- In the gln definition use D = closure of the derived group of the
identity component. There is no simplicity assumption on A. -/
def maximalNormals (D : Subgroup A) : Set (Subgroup A) :=
  {m | Maximal (fun N : Subgroup A => IsClosed (N : Set A) ∧ N < D ∧ ⁅D, N⁆ ≤ N) m}

section Flat
variable [IsTopologicalGroup A]

def flatPart (C D : Subgroup A) : Subgroup A :=
  C ⊓ D ⊓ ⨅ m ∈ maximalNormals D, ⁅D, m⁆.topologicalClosure

/-- The coordinate kernels K need only be subgroups of the ambient group.
They need not be normal in A. This allows permutation of simple factors. -/
theorem flat_vanishes (C D : Subgroup A) {ι : Type} (K M : ι → Subgroup A)
    (closed : ∀ i, IsClosed (K i : Set A)) (mx : ∀ i, M i ∈ maximalNormals D)
    (central : ∀ i, ∀ x ∈ D, ∀ y ∈ M i, ⁅x,y⁆ ∈ K i)
    (sep : ∀ x ∈ D, (∀ i, x ∈ K i) → x = 1) : flatPart C D = ⊥ := by
  apply bot_unique
  intro x hx
  apply Subgroup.mem_bot.mpr
  refine sep x hx.1.2 fun i => ?_
  have le : ⁅D, M i⁆ ≤ K i := Subgroup.commutator_le.mpr (central i)
  exact (Subgroup.topologicalClosure_minimal _ le (closed i))
    (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hx.2 (M i)) (mx i))

end Flat

theorem trivial_quotient (N : Subgroup A) [N.Normal] (h : N = ⊥) :
    ∃ e : A ≃ₜ* A ⧸ N, ∀ a, e a = ↑a := by
  have i : Injective (QuotientGroup.mk (s := N)) := by
    intro x y he
    have m := QuotientGroup.eq.mp he
    simpa [h, inv_mul_eq_one] using m
  obtain ⟨e, he⟩ := same_fibres (f := id) IsQuotientMap.id (QuotientGroup.isQuotientMap_mk N)
    (fun _ _ => i.eq_iff.symm)
  have p (x : A) : e x = ↑x := he x
  have m (x y : A) : e (x*y) = e x * e y := by rw [p, p, p, QuotientGroup.mk_mul]
  exact ⟨⟨⟨e.toEquiv, m⟩, e.continuous, e.symm.continuous⟩, p⟩

/-- Lift an isogeny when triviality of its two defects is equivalent
and the product description kills one. The representative identity
transports all the extra labels of the quotient isomorphism. -/
theorem lift_isogeny (N : Subgroup A) (M : Subgroup B) [N.Normal] [M.Normal]
    (both : N = ⊥ ↔ M = ⊥) (one : M = ⊥) (e : (A ⧸ N) ≃ₜ* (B ⧸ M)) :
    ∃ u : A ≃ₜ* B, ∀ a : A, e ↑a = ↑(u a) := by
  obtain ⟨f,hf⟩ := trivial_quotient N (both.mpr one)
  obtain ⟨g,hg⟩ := trivial_quotient M one
  refine ⟨(f.trans e).trans g.symm, fun a => ?_⟩
  change e ↑a = ↑(g.symm (e (f a)))
  rw [← hg, g.apply_symm_apply, hf]

omit [Group A] in
/-- A compact set of admissible conjugators may be smaller than A.
The test can be indexed by pairs (local input, quotient coordinate).
The same conjugator must pass every constraint in the finite list. -/
theorem joint_test {ι : Type} (C : Set A) (hc : IsCompact C)
    (P : ι → A → Prop) (closed : ∀ i, IsClosed {a | P i a}) :
    (∃ a ∈ C, ∀ i, P i a) ↔ ∀ s : Finset ι, ∃ a ∈ C, ∀ i ∈ s, P i a := by
  constructor
  · rintro ⟨a,ha,p⟩ s
    exact ⟨a, ha, fun i _ => p i⟩
  · intro h
    obtain ⟨a,ha,ha'⟩ := hc.inter_iInter_nonempty (fun i => {a | P i a}) closed
      (fun s => by
        obtain ⟨a,ha,p⟩ := h s
        exact ⟨a,ha,mem_iInter.mpr fun i => mem_iInter.mpr (p i)⟩)
    exact ⟨a,ha,mem_iInter.mp ha'⟩

theorem simultaneous_conjugacy [IsTopologicalGroup A] [T2Space A]
    {ι : Type} (C : Set A) (hc : IsCompact C) (a b : ι → A) :
    (∃ z ∈ C, ∀ i, z * a i * z⁻¹ = b i) ↔
      ∀ s : Finset ι, ∃ z ∈ C, ∀ i ∈ s, z * a i * z⁻¹ = b i := by
  exact joint_test C hc (fun i z => z * a i * z⁻¹ = b i)
    (fun i => isClosed_eq (by fun_prop) continuous_const)

end
end ReturnComparison
