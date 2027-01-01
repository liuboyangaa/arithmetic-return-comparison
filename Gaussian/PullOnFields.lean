import Gaussian.KeepsRational

/-! On every field, pullback gives the previously constructed
correspondence with its precise cofinite all-branch tests. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations Function Set Filter Topology
open LocalLanglandsTheory
open scoped Classical
namespace Parameters
open Twisted
variable {D D' : Datum} {K : Type} [Field K] [NumberField K] {η : K →+* Qb}
    {u : Spectrum.positive (fieldGroup D η)} {u' : Spectrum.positive (fieldGroup D' η)}
variable {e : D.Z ≃ₜ* D'.Z} {f g : D.Z → ℂ}
open Spectrum RamanujanSelberg
variable {n : ℕ} {ρ : D'.Z → Mat n} {Y : RealIsobaricSum K}

structure RationalComparison (D D' : Datum) (e : D.Z ≃ₜ* D'.Z) : Prop where
  lies (x) : D'.gal (e x) = D.gal x
  opens : IsOpenMap D.gal
  base : Correspondence D baseQ
  reads : RationalRead e

namespace RationalComparison
variable (C : RationalComparison D D' e)

omit [NumberField K] in
theorem rep (a : ∀ x, D'.gal (e x) = D.gal x) (h : D'.IsRep η ρ) :
    D.IsRep η (ρ ∘ e) where
  one := by rw [comp_apply,map_one,h.one]
  mul x y l r := by
    rw [comp_apply,comp_apply,comp_apply,map_mul]
    exact h.mul _ _ ((lies_iff a _ _).mpr l) ((lies_iff a _ _).mpr r)
  unitary x l := h.unitary _ ((lies_iff a _ _).mpr l)
  cont := h.cont.comp e.continuous.continuousOn fun _ l => (lies_iff a _ _).mpr l

omit [NumberField K] in
theorem rep_iff (a : ∀ x, D'.gal (e x) = D.gal x) :
    D'.IsRep η ρ ↔ D.IsRep η (ρ ∘ e) := by
  refine ⟨rep a,fun l => ?_⟩
  have b (y) : D.gal (e.symm y) = D'.gal y := by rw [← a,e.apply_symm_apply]
  simpa [comp_def] using rep b l

theorem on_fields (h : Correspondence D η) (k : Correspondence D' η)
    (m : D'.IsRep η ρ) :
    recording D η (of_matrices (rep C.lies m)) = recording D' η (of_matrices m) := by
  obtain ⟨w,l,_⟩ := unique_comparison h k
  let u := w.symm (of_matrices m)
  have r : recording D η u = recording D' η (of_matrices m) :=
    (l u).symm.trans (congrArg _ (w.apply_symm_apply _))
  have b : u = of_matrices (rep C.lies m) :=
    Subtype.ext (funext fun x => all_fields C.lies C.opens C.base C.reads h k r x)
  exact b ▸ r

end RationalComparison
end Parameters
end ReturnComparison.Gaussian
