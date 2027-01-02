import Gaussian.UniformLabels

/-! Equality of the sets of realized labels is the full obstruction
to attachment transport along any rational comparison. Neither sets of
witnesses nor their ranks are compared in the input. -/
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

def RealizesLabel (D : Datum) (i : K →+* Qb) (Y : RealIsobaricSum K) : Prop :=
  ∃ n, ∃ ρ : D.Z → LocalLanglandsTheory.Mat n, D.Attached i ρ Y

theorem carry_label (C : RationalComparison D D' e)
    (r : RealizesLabel D i Y) (w : D'.Attached i τ Y) : D.Attached i (τ ∘ e) Y := by
  obtain ⟨_,ρ,t⟩ := r
  refine ⟨t.1,RationalComparison.rep C.lies w.2.1,?_⟩
  filter_upwards [t.2.2] with v a
  obtain ⟨b,k,l⟩ := a
  refine ⟨b,k,fun p x σ j c z => ?_⟩
  exact (attached_trace C t w ⟨_,loc_in_field z c⟩).symm.trans (l p x σ j c z)

theorem reflect_label (C : RationalComparison D D' e)
    (r : RealizesLabel D' i Y) (w : D.Attached i (τ ∘ e) Y) : D'.Attached i τ Y := by
  obtain ⟨_,ρ,t⟩ := r
  refine ⟨t.1,(RationalComparison.rep_iff C.lies).mpr w.2.1,?_⟩
  filter_upwards [t.2.2] with v a
  obtain ⟨b,k,l⟩ := a
  refine ⟨b,k,fun p x σ j c z => ?_⟩
  let y := D'.loc p x σ c
  have u : e.symm y ∈ fieldGroup D i := (lies_iff C.lies _ _).mp
    (by rw [e.apply_symm_apply];exact loc_in_field z c)
  have d := attached_trace C w t ⟨_,u⟩
  change (τ (e (e.symm y))).trace = (ρ (e (e.symm y))).trace at d
  rw [e.apply_symm_apply] at d
  exact d.trans (l p x σ j c z)

def CarriesLabel (i : K →+* Qb) (Y : RealIsobaricSum K) (e : D.Z ≃ₜ* D'.Z) : Prop :=
  ∀ n (ρ : D'.Z → LocalLanglandsTheory.Mat n), D'.Attached i ρ Y ↔ D.Attached i (ρ ∘ e) Y

theorem support_necessary (e : D.Z ≃ₜ* D'.Z) (h : CarriesLabel (D := D) (D' := D') i Y e) :
    RealizesLabel D i Y ↔ RealizesLabel D' i Y := by
  constructor
  · rintro ⟨n,ρ,t⟩
    refine ⟨n,ρ ∘ e.symm,(h _ _).mpr ?_⟩
    rwa [Function.comp_assoc,show ⇑e.symm ∘ ⇑e = id from funext e.symm_apply_apply,Function.comp_id]
  · rintro ⟨n,ρ,t⟩
    exact ⟨n,_,(h _ _).mp t⟩

theorem support_iff (C : RationalComparison D D' e) :
    CarriesLabel (D := D) (D' := D') i Y e ↔ (RealizesLabel D i Y ↔ RealizesLabel D' i Y) := by
  refine ⟨support_necessary e,fun h n ρ => ⟨fun a => ?_,fun b => ?_⟩⟩
  · exact carry_label C (h.mpr ⟨_,_,a⟩) a
  · exact reflect_label C (h.mp ⟨_,_,b⟩) b

end WeilDescent
end ReturnComparison.Gaussian
