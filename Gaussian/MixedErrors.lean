import Gaussian.MixedTests

noncomputable section
namespace ReturnComparison.Gaussian
namespace MixedMoments
open Function Filter Set
open scoped Classical
variable {I P J A B Y : Type} [Group A] [Group B] [MetricSpace Y]
    {F : P → A → Prop} {G : P → B → Prop} {p : J → A → Y} {q : J → B → Y}

theorem tolerance {T : Type} (s : Finset T) (r : T → ℝ) (a : ∀ i, 0 < r i) :
    ∃ e : ℝ, 0 < e ∧ ∀ i ∈ s, e ≤ r i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert i t _ ih =>
    obtain ⟨e,p,h⟩ := ih
    refine ⟨min (r i) e,lt_min (a i) p,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|b
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (h _ b)

theorem compact_errors {X T : Type} [TopologicalSpace X] [CompactSpace X]
    (E : T → X → ℝ) (c : ∀ i, Continuous (E i))
    (a : ∀ d : Finset T, ∀ e : ℝ, 0 < e → ∃ x, ∀ i ∈ d, E i x ≤ e) :
    ∃ x, ∀ i, E i x ≤ 0 := by
  let C (i : T × {r : ℝ // 0 < r}) := {x | E i.1 x ≤ i.2.val}
  have p (s : Finset (T × {r : ℝ // 0 < r})) : (⋂ i ∈ s, C i).Nonempty := by
    obtain ⟨e,f,b⟩ := tolerance s (fun i => i.2.val) (fun i => i.2.property)
    obtain ⟨x,m⟩ := a (s.image Prod.fst) e f
    exact ⟨x,mem_iInter.mpr fun i => mem_iInter.mpr fun j =>
      (m _ (Finset.mem_image_of_mem _ j)).trans (b i j)⟩
  obtain ⟨x,k⟩ := CompactSpace.iInter_nonempty (t := C)
    (fun i => isClosed_le (c i.1) continuous_const) p
  refine ⟨x,fun i => le_of_not_gt fun h => ?_⟩
  obtain ⟨r,u,v⟩ := exists_between h
  exact v.not_ge (mem_iInter.mp k (i,⟨r,u⟩))

end MixedMoments
end ReturnComparison.Gaussian
