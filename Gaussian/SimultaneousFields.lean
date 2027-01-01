import Gaussian.SameAutomorphic

/-! Upgrade the original central isogeny to a SINGLE comparison preserving
every Attached predicate and all field subgroups, with no hypothesis
comparing local maps, time sections or automorphic labels separately. -/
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

omit [IsTopologicalGroup H] in
theorem of_keeps [CompactSpace G] (h : Correspondence D baseQ) (l : Correspondence D' baseQ)
    (a : CentralKernel.Preserves S.frobenius T.frobenius S.γ T.γ w) :
    RationalComparison D D' (S.lift T w) :=
  ⟨S.over_gal T a.1,S.open_map,h,S.rational T h l a.2⟩

theorem simultaneous [CompactSpace G] [CompactSpace H] [T2Space H]
    (h : Correspondence D baseQ) (l : Correspondence D' baseQ)
    (iso : Isogenous S.frobenius T.frobenius S.γ T.γ)
    (s : CentralKernel.Separated (Der H)) :
    ∃ w : G ≃ₜ* H, CentralKernel.Preserves S.frobenius T.frobenius S.γ T.γ w ∧
      RationalComparison D D' (S.lift T w) ∧
      (∀ v, CentralKernel.Preserves S.frobenius T.frobenius S.γ T.γ v →
        ∃ y ∈ componentMapKernel S.γ, ∀ x, v x = w (y * x * y⁻¹)) ∧
      ∀ (K : Type) [Field K] [NumberField K] (η : K →+* Qb),
        Correspondence D η → Correspondence D' η →
        ∀ n (ρ : D'.Z → LocalLanglandsTheory.Mat n) (Y : RamanujanSelberg.RealIsobaricSum K),
          D'.Attached η ρ Y ↔ D.Attached η (ρ ∘ S.lift T w) Y := by
  obtain ⟨w,t,u⟩ := CentralKernel.lift iso s
  have a := S.of_keeps T h l t
  exact ⟨w,t,a,u,fun _ _ _ _ k r _ _ _ => a.same_attached k r⟩

end Clock
end Parameters
end ReturnComparison.Gaussian
