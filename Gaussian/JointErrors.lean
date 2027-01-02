import Gaussian.MixedErrors

noncomputable section
namespace ReturnComparison.Gaussian
namespace JointDiagrams
open Function Set Filter MixedMoments
open scoped Classical

theorem closed_errors {X I : Type*} {J : Type} [TopologicalSpace X] {K : Set X}
    (s : IsCompact K) (C : I → Set X) (c : ∀ i, IsClosed (C i))
    (E : J → X → ℝ) (u : ∀ j, Continuous (E j))
    (a : ∀ d : Finset I, ∀ b : Finset J, ∀ r : ℝ, 0 < r →
      ∃ x ∈ K, (∀ i ∈ d, x ∈ C i) ∧ ∀ j ∈ b, E j x ≤ r) :
    ∃ x ∈ K, (∀ i, x ∈ C i) ∧ ∀ j, E j x ≤ 0 := by
  let R := ⋂ j, {x | E j x ≤ 0}
  have w : IsClosed R := isClosed_iInter fun j => isClosed_le (u j) continuous_const
  have z (d : Finset I) : (K ∩ R ∩ ⋂ i ∈ d, C i).Nonempty := by
    let S := K ∩ ⋂ i ∈ d, C i
    have k : IsCompact S := s.inter_right (isClosed_biInter fun i _ => c i)
    let B (i : J × {r : ℝ // 0 < r}) := {x | E i.1 x ≤ i.2.val}
    have v (b : Finset (J × {r : ℝ // 0 < r})) : (S ∩ ⋂ i ∈ b, B i).Nonempty := by
      obtain ⟨r,h,u⟩ := tolerance b (fun i => i.2.val) (fun i => i.2.property)
      obtain ⟨x,p,l,f⟩ := a d (b.image Prod.fst) r h
      exact ⟨x,⟨p,mem_iInter.mpr fun i => mem_iInter.mpr (l i)⟩,
        mem_iInter.mpr fun i => mem_iInter.mpr fun t =>
          (f i.1 (Finset.mem_image_of_mem _ t)).trans (u i t)⟩
    obtain ⟨x,g,e⟩ := k.inter_iInter_nonempty B
      (fun i => isClosed_le (u i.1) continuous_const) v
    refine ⟨x,⟨g.1,mem_iInter.mpr fun j => ?_⟩,g.2⟩
    change E j x ≤ 0
    apply le_of_not_gt
    intro h
    obtain ⟨r,p,q⟩ := exists_between h
    exact q.not_ge (mem_iInter.mp e (j,⟨r,p⟩))
  obtain ⟨x,⟨b,g⟩,l⟩ := (s.inter_right w).inter_iInter_nonempty C c z
  exact ⟨x,b,mem_iInter.mp l,fun j => mem_iInter.mp g j⟩

end JointDiagrams
end ReturnComparison.Gaussian
