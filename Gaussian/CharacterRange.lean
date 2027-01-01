import Gaussian.CharacterTables

/-! Characterize the image without choosing a representation. In
particular the absolute image depends on the theta input, not on a
cover or the labelling data. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Integers
open LanglandsGroupTheory Filter Topology Set
open GaussianFoundations.Ideles (Place)
open Maass.Legs (primesAbove eventually_primesAbove)

namespace Spectrum
variable {L : Lin} [World L] [Integers.Large L] {Θ : Theta L}
  {Z : Flow} {N : Cover Θ Z} {E : Type} [Field E] [NumberField E]
  (Λ : Labels N E) {A B : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [CompactSpace A] [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [CompactSpace B]
  {X : Type} [TopologicalSpace X] [T2Space X]

variable {n m : ℕ} {ρ : Λ.group →ₜ* U n} {σ : Λ.group →ₜ* U m}
  {a b : Place E → ℂ}

open Automorphic
variable {G : Type} [Group G] [TopologicalSpace G]

def germSum (α : Place E → Multiset ℂ) : Table E := ↑(fun v => (α v).sum)

theorem record_range (t : Table E) :
    t ∈ (record Λ).rangeS ↔ ∃ α, Λ.Represents α ∧ germSum α = t := by
  constructor
  · rintro ⟨χ,rfl⟩
    obtain ⟨n,ρ,rfl⟩ := exists_rep χ
    let α (v) := (ρ (testPoint Λ v)).val.charpoly.roots
    refine ⟨α,Labels.represents_of_exists ρ ?_,?_⟩
    · filter_upwards [testPoint_spec Λ] with v f using ⟨_,f,rfl⟩
    · symm
      apply record_iff.mpr
      filter_upwards [testPoint_spec Λ] with v f _
      exact ⟨_,f,by rw [tr,Matrix.trace_eq_sum_roots_charpoly]⟩
  · rintro ⟨α,⟨_,ρ,h⟩,rfl⟩
    exact ⟨of_rep ρ,record_iff.mpr (reads_of_spectrum h)⟩

def realized (Θ : Theta L) (E : Type) [Field E] [NumberField E] : Set (Table E) :=
  {t | ∃ α, Represents Θ α ∧ germSum α = t}

theorem record_absolute (s : IsAbsolute N) :
    ((record Λ).rangeS : Set (Table E)) = realized Θ E := by
  ext t
  exact (record_range Λ t).trans
    ⟨fun ⟨α,h,e⟩ => ⟨α,⟨_,_,Λ,h⟩,e⟩,fun ⟨α,h,e⟩ => ⟨α,(h.absolute s).2 Λ,e⟩⟩

theorem observation_unique {C D T : Type} [Semiring C] [Semiring D] [Semiring T]
    {f : C →+* T} {g : D →+* T} (i : Function.Injective f) (j : Function.Injective g)
    (s : (f.rangeS : Set T) = g.rangeS) :
    ∃! e : C ≃+* D, ∀ χ, g (e χ) = f χ := by
  have b : ∀ c, ∃ d, g d = f c := fun c =>
    show f c ∈ (g.rangeS : Set T) from s ▸ (show f c ∈ (f.rangeS : Set T) from ⟨_,rfl⟩)
  choose h k using b
  have bij : Function.Bijective h := by
    constructor
    · intro a b e
      exact i ((k a).symm.trans ((congrArg g e).trans (k b)))
    · intro d
      have m : g d ∈ (f.rangeS : Set T) := s.symm ▸
        (show g d ∈ (g.rangeS : Set T) from ⟨_,rfl⟩)
      obtain ⟨c,q⟩ := m
      exact ⟨c,j ((k _).trans q)⟩
  exact ⟨⟨Equiv.ofBijective h bij,fun a b => j (by
        change g (h (a * b)) = g (h a * h b)
        rw [k,map_mul,map_mul,k,k]),
      fun a b => j (by
        change g (h (a + b)) = g (h a + h b)
        rw [k,map_add,map_add,k,k])⟩,k,
    fun e w => RingEquiv.ext fun x => j ((w x).trans (k x).symm)⟩

end Spectrum

end ReturnComparison.Gaussian
