import Gaussian.CentralTest
import Gaussian.OpenWreath

/-! The closed derived subgroup of the identity component does not change
on passing to an open subgroup. In particular the target separation test
is required only once. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace OpenGroups
open GeneralLinearForms.Unique GaussianFoundations Subgroup Function
open scoped Classical Topology

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  {U : Subgroup K}

theorem comp_map (o : IsOpen (U : Set K)) :
    (connectedComponentOfOne U).map U.subtype = connectedComponentOfOne K := by
  have h : IsClopen (U : Set K) := ⟨U.isClosed_of_isOpen o,o⟩
  exact SetLike.coe_injective ((connectedComponentIn_eq_image (F := (U : Set K))
    U.one_mem).symm.trans (h.connectedComponentIn_eq U.one_mem))

theorem der_map (o : IsOpen (U : Set K)) : (Der U).map U.subtype = Der K := by
  have e (A : Subgroup U) :
      A.topologicalClosure.map U.subtype = (A.map U.subtype).topologicalClosure :=
    SetLike.coe_injective ((IsClosedMap.closure_image_eq_of_continuous
      (U.isClosed_of_isOpen o).isClosedMap_subtype_val continuous_subtype_val (A : Set U)).symm)
  unfold Der
  rw [e, map_commutator, comp_map o]

theorem der_mem (o : IsOpen (U : Set K)) (x : U) :
    x ∈ Der U ↔ (x : K) ∈ Der K := by
  rw [← der_map o]
  exact ⟨fun u => ⟨x,u,rfl⟩,fun ⟨y,i,e⟩ => (show y = x from Subtype.ext e) ▸ i⟩

theorem der_separated (o : IsOpen (U : Set K)) (s : CentralKernel.Separated (Der K)) :
    CentralKernel.Separated (Der U) := by
  let f : Der U →ₜ* Der K :=
    ⟨(U.subtype.comp (Der U).subtype).codRestrict _ fun x => (der_mem o x).mp x.2,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have t : Surjective f := by
    intro y
    obtain ⟨x,i,h⟩ := (show y.1 ∈ (Der U).map U.subtype by rw [der_map o]; exact y.2)
    exact ⟨⟨x,i⟩,Subtype.ext h⟩
  intro x n
  have m : f x ≠ 1 := fun h => n (Subtype.ext (Subtype.ext (congrArg (fun z : Der K => (z : K)) h)))
  obtain ⟨A,_,_,_,_,π,r,a,b⟩ := s _ m
  exact ⟨A,_,_,inferInstance,inferInstance,π.comp f,r.comp t,a,b⟩

end OpenGroups

end ReturnComparison.Gaussian
