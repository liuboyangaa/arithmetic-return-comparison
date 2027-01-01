import Gaussian.Datum
import Gaussian.FiniteInduction

/-! Openness and finite index of every field subgroup from the
actual raw interface. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GeneralLinearForms.Unique GaussianFoundations Function Set Filter Topology
open LocalLanglandsTheory
open scoped Classical
namespace Parameters
open Twisted
variable {D D' : Datum} {K : Type} [Field K] [NumberField K] {η : K →+* Qb}
    {u : Spectrum.positive (fieldGroup D η)} {u' : Spectrum.positive (fieldGroup D' η)}

def galmap (D : Datum) : D.Z →ₜ* GQ := ⟨D.gal,datum_continuous D.isOpen⟩

def baseQ : ℚ →+* Qb := algebraMap ℚ Qb

theorem base_mem (D : Datum) (x : D.Z) : x ∈ fieldGroup D baseQ :=
  fun a => (D.gal x).commutes a

def absolute (η : K →+* Qb) : K →ₐ[ℚ] Qb := ⟨η, by intro q; simp⟩

def fixing (η : K →+* Qb) : Subgroup GQ := (absolute η).fieldRange.fixingSubgroup

theorem fixing_open (η : K →+* Qb) : IsOpen (fixing η : Set GQ) := by
  have : FiniteDimensional ℚ (absolute η).fieldRange :=
    Module.Finite.of_surjective (absolute η).equivFieldRange.toLinearMap
      (absolute η).equivFieldRange.surjective
  exact (absolute η).fieldRange.fixingSubgroup_isOpen

theorem at_field (D : Datum) (η : K →+* Qb) (x : D.Z) :
    x ∈ fieldGroup D η ↔ galmap D x ∈ fixing η := by
  rw [fixing,IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · rintro h _ ⟨a,rfl⟩
    exact h a
  · exact fun h a => h _ ⟨a,rfl⟩

theorem field_open (D : Datum) (η : K →+* Qb) : IsOpen (fieldGroup D η : Set D.Z) := by
  have r : (fieldGroup D η : Set D.Z) = galmap D ⁻¹' (fixing η : Set GQ) :=
    Set.ext (at_field _ _)
  rw [r]
  exact (fixing_open η).preimage (galmap D).continuous

theorem finite_sheets (D : Datum) (η : K →+* Qb) : Finite (D.Z ⧸ fieldGroup D η) := by
  have := (fixing η).quotient_finite_of_isOpen (fixing_open η)
  refine Finite.of_injective (fun c : D.Z ⧸ fieldGroup D η =>
    (QuotientGroup.mk (galmap D c.out) : GQ ⧸ fixing η)) ?_
  intro c d e
  have h : c.out⁻¹ * d.out ∈ fieldGroup D η :=
    (at_field _ _ _).mpr (by rw [map_mul,map_inv];exact QuotientGroup.eq.mp e)
  exact c.out_eq.symm.trans ((QuotientGroup.eq.mpr h).trans d.out_eq)

end Parameters
end ReturnComparison.Gaussian
