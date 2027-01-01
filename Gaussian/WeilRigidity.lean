import Gaussian.WeilTower

/-! Comparison over a fixed Weil quotient.
Cofinal Artin agreement together with equality on Galois projections
is equivalent to a SINGLE conjugation by an element in the Galois kernel. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open NumberField Filter Topology Function GaussianFoundations.Ideles
open SteinbergRankThree (adeleMap₃ adeleMap_comp₂ continuous_adeleMap₄ adeleMap_algebraMap₆)
open Maass.Legs.ReciprocityClassField.ClassField (both ext_both adeleMap_both₂ both_self
  exists_classMap arch_adeleMap₃ ev_adeleMap_eq_one_iff)
open GeneralLinearForms.MainStatements₂.Weil2
open GaussianFoundations.Motives (Qbar GalQ)
variable {E F K : Type} [Field E] [NumberField E] [Field F] [NumberField F]
    [Field K] [NumberField K] {W : Candidate}

variable {i : F →+* Qbar} {u v w : W.W}

variable {Z : Type} [Group Z] {α β : Z →* W.W}
open GaussianFoundations.Motives.Fields

def Inner (α β : Z →* W.W) : Prop :=
  ∃ u, W.gal u = 1 ∧ ∀ z, β z = u * α z * u⁻¹

theorem rigidity (h : W.IsWeil) (m : Over α β) (t : Cofinal α β) :
    Inner α β := by
  obtain ⟨u,r⟩ := all_layers h m t
  refine ⟨u,?_,fun z => ?_⟩
  · apply AlgEquiv.ext
    intro x
    obtain ⟨n,b⟩ := exists_mem_layer x
    exact sub_iff.mp (r n).1 ⟨x,b⟩
  · apply mul_inv_eq_one.mp
    exact h.limit _ fun _ _ _ j => (solve_every h r j).2 z

theorem artin_of_inner (h : W.IsWeil) (p : Inner α β) (i : F →+* Qbar) :
    Agrees α β i := by
  obtain ⟨u,b,e⟩ := p
  have a : u ∈ W.sub i := sub_iff.mpr fun x => by rw [b];rfl
  intro z r
  rw [e,transported h _ r a]

theorem inner_iff (h : W.IsWeil) :
    Inner α β ↔ Over α β ∧ Cofinal α β := by
  refine ⟨fun p => ⟨?_,(Filter.Eventually.of_forall
    (fun n => artin_of_inner h p (towerAt n))).frequently⟩,fun r => rigidity h r.1 r.2⟩
  obtain ⟨u,b,e⟩ := p
  intro z
  rw [e,map_mul,map_mul,map_inv,b,inv_one,mul_one,one_mul]

end WeilDescent
end ReturnComparison.Gaussian
