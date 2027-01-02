import Gaussian.TupleDensity
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section
namespace ReturnComparison.Gaussian
namespace MixedMoments
open Function Filter Set
open scoped Classical
variable {I P J A B Y : Type} [Group A] [Group B] [MetricSpace Y]
    {F : P → A → Prop} {G : P → B → Prop} {p : J → A → Y} {q : J → B → Y}

def triple {H : Type} [Group H] (x : I → H) (a b c : I) : H := x a * x b * (x c)⁻¹

def error (p : J → A → Y) (q : J → B → Y) (x : I → A) (y : I → B)
    (j : J) (a b c : I) : ℝ := dist (p j (triple x a b c)) (q j (triple y a b c))

def Fits (p : J → A → Y) (q : J → B → Y) (x : I → A) (y : I → B)
    (d : Finset J) (r : ℝ) : Prop := ∀ j ∈ d, ∀ a b c, error p q x y j a b c ≤ r

def Mixed (F : P → A → Prop) (G : P → B → Prop) (p : J → A → Y) (q : J → B → Y) : Prop :=
  ∀ (I : Type) [Fintype I] (d : Finset J) (r : ℝ), 0 < r → ∀ b : Finset P,
    ∃ l : Finset P, ∀ x : I → A, Samples F l x →
      ∃ y : I → B, Samples G b y ∧ Fits p q x y d r

def Rich {H : Type} [TopologicalSpace H] (D : P → H → Prop) : Prop :=
  ∀ O : Set H, IsOpen O → O.Nonempty → {p | ∃ x ∈ O, D p x}.Infinite

variable [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalGroup A]
    [IsTopologicalGroup B]

theorem error_cont (u : ∀ j, Continuous (p j)) (v : ∀ j, Continuous (q j))
    (j : J) (a b c : I) :
    Continuous (fun z : (I → A) × (I → B) => error p q z.1 z.2 j a b c) := by
  unfold error triple
  exact ((u j).comp (by fun_prop)).dist ((v j).comp (by fun_prop))

theorem closed_fits (u : ∀ j, Continuous (p j)) (v : ∀ j, Continuous (q j))
    (d : Finset J) (r : ℝ) :
    IsClosed {z : (I → A) × (I → B) | Fits p q z.1 z.2 d r} := by
  simp only [Fits,ofPred_forall]
  exact isClosed_biInter fun j _ => isClosed_iInter fun a => isClosed_iInter fun b =>
    isClosed_iInter fun c => isClosed_le (error_cont u v j a b c) continuous_const

theorem all_fits [CompactSpace B] [Fintype I] [Nonempty P]
    (u : ∀ j, Continuous (p j)) (v : ∀ j, Continuous (q j)) (a : Rich F)
    (m : Mixed F G p q) (x : I → A) (d : Finset J) {r : ℝ} (h : 0 < r) :
    ∃ y : I → B, Fits p q x y d r := by
  obtain ⟨l,k⟩ := m I d r h ∅
  have e := isClosedMap_fst_of_compactSpace _ (closed_fits (I := I) u v d r)
  have z : {t : I → A | Samples F l t} ⊆
      Prod.fst '' {w : (I → A) × (I → B) | Fits p q w.1 w.2 d r} := by
    intro t s
    obtain ⟨y,_,g⟩ := k t s
    exact ⟨(t,y),g,rfl⟩
  obtain ⟨⟨_,y⟩,j,rfl⟩ := closure_minimal z e (dense a l x)
  exact ⟨y,j⟩

end MixedMoments
end ReturnComparison.Gaussian
