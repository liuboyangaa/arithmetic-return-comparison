import Gaussian.TotalCharacter
import Gaussian.ActualSheets

/-! The only comparison hypothesis will be cofinite rational tests
of ordinary full-group characters. No comparison on any extension
is required. -/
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

def RationalRead {D D' : Datum} (e : D.Z ≃ₜ* D'.Z) : Prop :=
  ∀ f : D.Z → ℂ, IsUnitaryRepCharacter f →
    ∀ᶠ p : Nat.Primes in cofinite, ∀ s : Test baseQ, s.p = p →
      f (s.value D).val = f (e.symm (s.value D').val)

omit [NumberField K] in
theorem restriction_positive (h : IsUnitaryRepCharacter f) (η : K →+* Qb) :
    (fun z : fieldGroup D η => f z) ∈ Spectrum.positive (fieldGroup D η) := by
  obtain ⟨n,ρ,rfl⟩ := h
  exact (Spectrum.of_rep (ρ.comp ⟨(fieldGroup D η).subtype,continuous_subtype_val⟩)).property

theorem rational_separation (h : Correspondence D baseQ)
    (k : IsUnitaryRepCharacter f) (l : IsUnitaryRepCharacter g)
    (r : ∀ᶠ p : Nat.Primes in cofinite, ∀ s : Test baseQ, s.p = p →
      f (s.value D).val = g (s.value D).val) : f = g := by
  have u : (⟨_,restriction_positive k baseQ⟩ : Spectrum.positive (fieldGroup D baseQ)) =
      ⟨_,restriction_positive l baseQ⟩ := recording_injective h (recordings_eq.mpr r)
  exact funext fun z => congrFun (congrArg Subtype.val u) ⟨z,base_mem D z⟩

theorem rational_bridge (h : Correspondence D baseQ) (q : RationalRead (D := D) (D' := D') e)
    (k : IsUnitaryRepCharacter f) (l : IsUnitaryRepCharacter g)
    (r : ∀ᶠ p : Nat.Primes in cofinite, ∀ s : Test baseQ, s.p = p →
      f (s.value D).val = g (e.symm (s.value D').val)) : f = g := by
  refine rational_separation h k l ?_
  filter_upwards [r,q g l] with p b c s u
  exact (b s u).trans (c s u).symm

end Parameters
end ReturnComparison.Gaussian
