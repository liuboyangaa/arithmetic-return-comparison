import Gaussian.OpenComponent
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.OrbitProducts
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.SchurOrthogonality

/-! Characterization of the closed derived group by open subgroups.
The ambient group need not be a Langlands group. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace OpenGroups
open GeneralLinearForms.Unique GaussianFoundations Subgroup Function
open scoped Classical Topology

variable {G Γ : Cpt}

open scoped commutatorElement

theorem on_commutator {V : Subgroup G} (o : IsOpen (V : Set G))
    (χ : V →ₜ* Circle) (x : V) (m : (x : G) ∈ (⁅V,V⁆ : Subgroup G).topologicalClosure) :
    χ x = 1 := by
  apply (CentralKernel.cut_mem x).mp
  refine Subgroup.topologicalClosure_minimal _ ?_
    (CentralKernel.cut_closed (V.isClosed_of_isOpen o) χ) m
  apply Subgroup.commutator_le.mpr
  intro a ha b hb
  refine ⟨⁅(⟨a,ha⟩ : V),(⟨b,hb⟩ : V)⁆,?_,rfl⟩
  change χ ⁅_,_⁆ = 1
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]

theorem component_chars [(Der G).Normal] (x : G0 G)
    (h : ∀ χ : G0 G →ₜ* Circle, χ x = 1) : x.1 ∈ Der G := by
  let B := G.sub (G0 G) isClosed_connectedComponent
  let N : Subgroup B := (Der G).comap (G0 G).subtype
  let Q := B.quot N ((isClosed_topologicalClosure _).preimage continuous_subtype_val)
  let f : B →ₜ* Q := ⟨QuotientGroup.mk' N,QuotientGroup.continuous_mk⟩
  have c (a b : Q) : a*b = b*a := by
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective N a
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective N b
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [← map_commutatorElement]
    apply (QuotientGroup.eq_one_iff _).mpr
    exact le_topologicalClosure _ (Subgroup.commutator_mem_commutator a.2 b.2)
  exact (QuotientGroup.eq_one_iff x (N := N)).mp
    (IdeleClassHilbertNinety.sep s_char Q c (f x) (fun ψ => h (ψ.comp f)))

theorem open_intersection (t : St_centre) {x : G} (j : x ∈ G0 G)
    (h : ∀ V : Subgroup G, IsOpen (V : Set G) → x ∈ (⁅V,V⁆ : Subgroup G).topologicalClosure) :
    x ∈ Der G := by
  obtain ⟨_,r,_,_,_,_,_,a⟩ := t.2 G
  apply component_chars (G := G) ⟨x,j⟩
  intro χ
  obtain ⟨V,ψ,o,l⟩ := a χ
  have k : x ∈ V := (show IsClopen (V : Set G) from
    ⟨V.isClosed_of_isOpen o.2,o.2⟩).connectedComponent_subset V.one_mem j
  exact (l ⟨x,j⟩ ⟨x,k⟩ rfl).symm.trans (on_commutator o.2 ψ _ (h V o.2))

end OpenGroups

end ReturnComparison.Gaussian
