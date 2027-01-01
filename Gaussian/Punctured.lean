import Gaussian.FilteredLimit

/-! A determining class on the punctured group. No global
local-finiteness assumption at the identity. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory Filter Topology Set MeasurableSpace
open TopologicalSpace (isOpen_sUnion_countable)
open scoped ENNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [m : MeasurableSpace G] [BorelSpace G]
  {S : Set (Set G)}

structure PuncturedBasis (S : Set (Set G)) : Prop where
  away : ∀ U ∈ S, IsOpen U ∧ 1 ∉ U
  inter : ∀ U ∈ S, ∀ V ∈ S, U ∩ V ∈ S
  refine : ∀ U : Set G, IsOpen U → 1 ∉ U → ∀ x ∈ U, ∃ V ∈ S, x ∈ V ∧ V ⊆ U

namespace PuncturedBasis

omit [T2Space G] [SecondCountableTopology G] [LocallyCompactSpace G] m [BorelSpace G] in
theorem pi (h : PuncturedBasis S) : IsPiSystem (insert {1} S) := by
  rintro U (rfl|u) V (rfl|v) ⟨x,b,c⟩
  · simp
  · exact False.elim ((h.away V v).2 ((show x = 1 from b) ▸ c))
  · exact False.elim ((h.away U u).2 ((show x = 1 from c) ▸ b))
  · exact .inr (h.inter _ u _ v)

omit [LocallyCompactSpace G] in
theorem generates (h : PuncturedBasis S) : m = generateFrom (insert {1} S) := by
  refine le_antisymm ?_ (generateFrom_le ?_)
  · rw [BorelSpace.measurable_eq (α := G)]
    apply generateFrom_le
    intro U (o : IsOpen U)
    let V := U \ {1}
    let R := {W ∈ S | W ⊆ V}
    have e : ⋃₀ R = V := by
      refine Subset.antisymm (sUnion_subset fun _ w => w.2) fun x b => ?_
      obtain ⟨W,w,t,l⟩ := h.refine V (o.sdiff isClosed_singleton)
        (fun k => k.2 rfl) x b
      exact ⟨W,⟨w,l⟩,t⟩
    obtain ⟨T,c,b,r⟩ := isOpen_sUnion_countable R fun W a => (h.away W a.1).1
    have j : MeasurableSet[generateFrom (insert {1} S)] V := by
      rw [← r.trans e]
      exact @MeasurableSet.sUnion _ _ _ c fun _ n => GenerateMeasurable.basic _ (.inr (b n).1)
    by_cases l : 1 ∈ U
    · rw [show U = V ∪ {1} by unfold V; exact (sdiff_union_of_subset
        (singleton_subset_iff.mpr l)).symm]
      exact j.union (GenerateMeasurable.basic _ (.inl rfl))
    · rwa [show V = U from Set.ext fun x =>
        ⟨And.left,fun k => ⟨k,fun b => l ((show x = 1 from b) ▸ k)⟩⟩] at j
  · rintro U (rfl|k)
    · exact measurableSet_singleton _
    · exact (h.away U k).1.measurableSet

theorem determines (h : PuncturedBasis S) {μ ν : Measure G}
    (f : ∀ K : Set G, IsCompact K → 1 ∉ K → μ K < ⊤)
    (e : μ {1} = 0) (e' : ν {1} = 0) (k : ∀ U ∈ S, μ U = ν U) : μ = ν := by
  let R := {U ∈ S | μ U < ⊤}
  obtain ⟨T,c,b,r⟩ := isOpen_sUnion_countable R fun W a => (h.away W a.1).1
  refine Measure.ext_of_generateFrom_of_cover_subset h.generates h.pi
    (T := insert {1} T) ?_ (c.insert _) ?_ ?_ ?_
  · rintro U (rfl|u)
    · exact .inl rfl
    · exact .inr (b u).1
  · rw [sUnion_insert,r]
    apply eq_univ_of_forall
    intro x
    by_cases a : x = 1
    · exact .inl a
    obtain ⟨K,d,m,l⟩ := exists_compact_subset (isOpen_compl_singleton (x := (1:G))) a
    have u : 1 ∉ K := fun t => l t rfl
    obtain ⟨U,o,j,g⟩ := h.refine _ isOpen_interior (fun t => u (interior_subset t)) x m
    exact .inr ⟨U,⟨o,(measure_mono (g.trans interior_subset)).trans_lt (f K d u)⟩,j⟩
  · rintro U (rfl|u)
    · simp [e]
    · exact (b u).2.ne
  · rintro U (rfl|u)
    · exact e.trans e'.symm
    · exact k U u

end PuncturedBasis

end ReturnComparison.Gaussian
