import Gaussian.Clock

/-! The real time subgroup is invisible to the Galois readout. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GeneralLinearForms.Unique GaussianFoundations Function Set Filter Topology
open LocalLanglandsTheory
open scoped Classical
namespace Parameters
open Twisted
variable {D D' : Datum} {K : Type} [Field K] [NumberField K] {η : K →+* Qb}
    {u : Spectrum.positive (fieldGroup D η)} {u' : Spectrum.positive (fieldGroup D' η)}
variable {e : D.Z ≃ₜ* D'.Z} {f g : D.Z → ℂ}
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

namespace Clock
variable (S : Clock D G) (T : Clock D' H) {w : G ≃ₜ* H}

omit [IsTopologicalGroup G] in
theorem forgets_time (k : Time × G →ₜ* GQ) (s : Time) : k (s,1) = 1 := by
  let : PreconnectedSpace Time := (inferInstance : PreconnectedSpace ℝ)
  have c : Continuous (fun u : Time => k (u,1)) := k.continuous.comp
    (continuous_id.prodMk continuous_const)
  have d := c.mapsTo_connectedComponent 1
    (show s ∈ connectedComponent (1 : Time) by
      rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)
  have a : k (s,1) = k (1,1) := by
    simpa only [connectedComponent_eq_singleton,mem_singleton_iff] using d
  exact a.trans (map_one k)

omit [IsTopologicalGroup G] in
theorem forgets_first (k : Time × G →ₜ* GQ) (z : Time × G) : k (1,z.2) = k z := by
  calc
    _ = k (z.1,1) * k (1,z.2) := by rw [forgets_time,one_mul]
    _ = _ := by rw [← map_mul]; simp

end Clock
end Parameters
end ReturnComparison.Gaussian
