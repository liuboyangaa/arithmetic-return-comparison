import Gaussian.MixedCompact
import Mathlib.Topology.Algebra.Group.Neighborhood

noncomputable section
namespace ReturnComparison.Gaussian
namespace MixedMoments
open Function Filter Set
open scoped Classical
variable {I P J A B Y : Type} [Group A] [Group B] [MetricSpace Y]
    {F : P → A → Prop} {G : P → B → Prop} {p : J → A → Y} {q : J → B → Y}

def Detects {H : Type} [Group H] (r : J → H → Y) : Prop :=
  ∀ x, (∀ j, r j x = r j 1) → x = 1

omit [MetricSpace Y] in
theorem Exact.hom {w : A → B} (l : Exact p q w)
    (h : ∀ j, p j 1 = q j 1) (d : Detects q) :
    ∃ f : A →* B, ∀ j x, p j x = q j (f x) := by
  have g (j) (x) : p j x = q j (w x) := by simpa using l j x x x
  have k (x y : A) : w (x * y) = w x * w y := by
    apply Eq.symm
    apply mul_inv_eq_one.mp
    refine d _ fun j => ?_
    rw [← l j x y (x * y),mul_inv_cancel,h]
  exact ⟨⟨⟨w,d _ fun j => (g j 1).symm.trans (h j)⟩,k⟩,g⟩

omit [MetricSpace Y] in
theorem inject {w : A →* B} (k : ∀ j x, p j x = q j (w x)) (d : Detects p) :
    Injective w := by
  rw [injective_iff_map_eq_one]
  intro x m
  exact d x fun j => by rw [k,k,m,map_one]

variable [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalGroup A]
    [IsTopologicalGroup B]

theorem automatic [CompactSpace B] (u : ∀ j, Continuous (p j)) (v : ∀ j, Continuous (q j))
    {w : A →* B} (k : ∀ j x, p j x = q j (w x)) (d : Detects q) : Continuous w := by
  let R (y : B) := fun j => q j y
  have l : Continuous R := continuous_pi v
  apply continuous_of_tendsto_nhds_one
  intro V m
  obtain ⟨O,e,o,i⟩ := mem_nhds_iff.mp m
  have r := o.isClosed_compl.isCompact.image l
  have s : Continuous (R ∘ w) := by
    apply continuous_pi
    intro j
    exact (u j).congr (k j)
  have z : 1 ∈ (R ∘ w) ⁻¹' (R '' Oᶜ)ᶜ := by
    rintro ⟨y,b,g⟩
    have a : y = 1 := d _ fun j => by
      simpa only [comp_apply,map_one,R] using congrFun g j
    exact b (a.symm ▸ i)
  apply Filter.mem_of_superset ((r.isClosed.isOpen_compl.preimage s).mem_nhds z)
  intro x b
  exact e (by by_contra f;exact b ⟨w x,f,rfl⟩)

end MixedMoments
end ReturnComparison.Gaussian
