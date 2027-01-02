import Gaussian.SatakeUnique

/-! A common isobaric label on a field suffices to compare
individual representations there. No field-level automorphy,
existence, uniqueness or compatibility law enters. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GeneralLinearForms.Unique (Cpt Der Hilbert pre IsOpenNormal)
open GaussianFoundations
open GaussianFoundations.Motives (GalQ)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open LocalLanglandsTheory NumberField Function
open Parameters Realization OpenGroups
variable {W : Candidate} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
    {D D' : LocalLanglandsTheory.Datum} {A B : Cpt}
    (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
    {φ : D.Z →ₜ* W.W} {φ' : D'.Z →ₜ* W.W}

open GaussianFoundations.Zeros (URep)
open scoped Classical

open RamanujanSelberg Filter Spectrum
variable {n m : ℕ} {ρ : D.Z → LocalLanglandsTheory.Mat n}
    {τ : D'.Z → LocalLanglandsTheory.Mat m} {Y : RealIsobaricSum K} {e : D.Z ≃ₜ* D'.Z}

theorem uniform_attached (r : D.Attached i ρ Y) (t : D'.Attached i τ Y) :
    UniformLifts (of_matrices r.2.1) (of_matrices t.2.1) := by
  filter_upwards [Maass.Legs.eventually_primesAbove.mpr (r.2.2.and t.2.2)] with p l s a x y b c
  obtain ⟨⟨_,w,j⟩,⟨_,d,k⟩⟩ := l _ (show s.v ∈ Maass.Legs.primesAbove K p by rw [← a];exact s.above)
  rw [isobaric_unique w d] at j
  exact (j _ _ _ _ _ (s.at_lift b)).trans (k _ _ _ _ _ (s.at_lift c)).symm

theorem attached_trace (C : RationalComparison D D' e)
    (r : D.Attached i ρ Y) (t : D'.Attached i τ Y) (x : fieldGroup D i) :
    (ρ x.val).trace = (τ (e x.val)).trace :=
  detect_uniform C.lies C.opens C.base C.reads (uniform_attached r t) x

end WeilDescent
end ReturnComparison.Gaussian
