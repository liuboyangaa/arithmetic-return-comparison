import Mathlib.Topology.Constructions
import Mathlib.Data.Set.Finite.Basic

noncomputable section
namespace ReturnComparison.Gaussian
namespace MixedMoments
open Function Filter Set
open scoped Classical
variable {I P A : Type} [TopologicalSpace A]

theorem distinct [Nonempty P] (u : I → Set P) (f : ∀ i, (u i).Infinite)
    (b : Finset P) (s : Finset I) :
    ∃ t : I → P, InjOn t s ∧ ∀ i ∈ s, t i ∈ u i ∧ t i ∉ b := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary _,by simp,by simp⟩
  | @insert i s l ih =>
    obtain ⟨t,j,a⟩ := ih
    obtain ⟨x,k,r⟩ := (f i).exists_notMem_finset (b ∪ s.image t)
    simp only [Finset.mem_union,Finset.mem_image,not_or,not_exists,not_and] at r
    let w (z : I) := if z = i then x else t z
    have h (y) (q : y ∈ s) : w y = t y := by
      have ne : y ≠ i := fun e => l (e ▸ q)
      simp [w,ne]
    refine ⟨w,?_,?_⟩
    · intro y hy z hz e
      simp only [Finset.mem_coe,Finset.mem_insert] at hy hz
      rcases hy with rfl|m <;> rcases hz with rfl|n
      · rfl
      · exact (r.2 _ n (by rw [← h _ n,← e];simp [w])).elim
      · exact (r.2 _ m (by rw [← h _ m,e];simp [w])).elim
      · exact j m n (by rw [← h _ m,← h _ n,e])
    · intro z m
      rcases Finset.mem_insert.mp m with rfl|n
      · simpa [w] using And.intro k r.1
      · rw [h _ n]
        exact a _ n

def Samples (F : P → A → Prop) (b : Finset P) (x : I → A) : Prop :=
  ∃ t : I → P, Injective t ∧ ∀ i, t i ∉ b ∧ F (t i) (x i)

theorem dense [Fintype I] [Nonempty P] {F : P → A → Prop}
    (a : ∀ O : Set A, IsOpen O → O.Nonempty → {p | ∃ x ∈ O, F p x}.Infinite)
    (b : Finset P) : Dense {x : I → A | Samples F b x} := by
  rw [dense_iff_inter_open]
  rintro O l ⟨x,h⟩
  obtain ⟨u,j,d⟩ := isOpen_pi_iff'.mp l x h
  obtain ⟨t,k,z⟩ := distinct (fun i => {p | ∃ y ∈ u i, F p y})
    (fun i => a _ (j i).1 ⟨_,(j i).2⟩) b Finset.univ
  choose y m n using fun i => (z i (Finset.mem_univ i)).1
  exact ⟨y,d (fun i _ => m i),t,fun _ _ e => k (Finset.mem_univ _) (Finset.mem_univ _) e,
    fun i => ⟨(z i (Finset.mem_univ i)).2,n i⟩⟩

end MixedMoments
end ReturnComparison.Gaussian
