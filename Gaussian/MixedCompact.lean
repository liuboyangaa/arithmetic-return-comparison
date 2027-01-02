import Gaussian.MixedErrors
import Gaussian.MixedNecessary

noncomputable section
namespace ReturnComparison.Gaussian
namespace MixedMoments
open Function Filter Set
open scoped Classical
variable {I P J A B Y : Type} [Group A] [Group B] [MetricSpace Y]
    {F : P → A → Prop} {G : P → B → Prop} {p : J → A → Y} {q : J → B → Y}

def Exact (p : J → A → Y) (q : J → B → Y) (w : A → B) : Prop :=
  ∀ j a b c, p j (a * b * c⁻¹) = q j (w a * w b * (w c)⁻¹)

variable [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalGroup A]
    [IsTopologicalGroup B]

theorem exact_mixed [CompactSpace B] [Nonempty P] (u : ∀ j, Continuous (p j))
    (v : ∀ j, Continuous (q j)) (a : Rich F) (m : Mixed F G p q) :
    ∃ w, Exact p q w := by
  let E (i : J × A × A × A) (w : A → B) := error p q id w i.1 i.2.1 i.2.2.1 i.2.2.2
  have c (i) : Continuous (E i) :=
    (error_cont u v i.1 i.2.1 i.2.2.1 i.2.2.2).comp (continuous_const.prodMk continuous_id)
  have h (d : Finset (J × A × A × A)) (e : ℝ) (b : 0 < e) :
      ∃ w, ∀ i ∈ d, E i w ≤ e := by
    let s := d.image (fun i => i.2.1) ∪ d.image (fun i => i.2.2.1) ∪ d.image (fun i => i.2.2.2)
    obtain ⟨y,r⟩ := all_fits u v a m (fun x : s => x.val) (d.image Prod.fst) b
    let w (x : A) := if t : x ∈ s then y ⟨x,t⟩ else 1
    have g (x : A) (t : x ∈ s) : w x = y ⟨x,t⟩ := by simp [w,t]
    refine ⟨w,fun i k => ?_⟩
    have l : i.2.1 ∈ s := Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem (fun i : J × A × A × A => i.2.1) k))
    have l' : i.2.2.1 ∈ s := Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun i : J × A × A × A => i.2.2.1) k))
    have l'' : i.2.2.2 ∈ s := Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun i : J × A × A × A => i.2.2.2) k)
    unfold E error triple
    rw [g _ l,g _ l',g _ l'']
    exact r i.1 (Finset.mem_image_of_mem Prod.fst k) ⟨_,l⟩ ⟨_,l'⟩ ⟨_,l''⟩
  obtain ⟨w,k⟩ := compact_errors E c h
  exact ⟨w,fun j x y z => eq_of_dist_eq_zero (le_antisymm (k (j,x,y,z)) dist_nonneg)⟩

end MixedMoments
end ReturnComparison.Gaussian
