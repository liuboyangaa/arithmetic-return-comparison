import Gaussian.SheetTables
import Gaussian.RationalRead

/-! Transport the target character back to the *same* field subgroup
without assuming anything about its values. -/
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
variable (a : ∀ x, D'.gal (e x) = D.gal x)

omit [NumberField K] in
theorem zero_char (u : Spectrum.positive (fieldGroup D η)) :
    IsCharacterOn₂ (fieldGroup D η) (extendZero u) := by
  rw [IsCharacterOn₂,positive_iff]
  exact (funext (zero_on u)).symm ▸ u.property

omit [NumberField K] in
theorem zero_off (u : Spectrum.positive (fieldGroup D η)) (z : D.Z)
    (k : z ∉ fieldGroup D η) : extendZero u z = 0 := dite_eq_right k

include a in
omit [NumberField K] in
theorem lies_iff (η : K →+* Qb) (z : D.Z) :
    e z ∈ fieldGroup D' η ↔ z ∈ fieldGroup D η := by
  change (∀ t, D'.gal (e z) (η t) = η t) ↔ ∀ t, D.gal z (η t) = η t
  rw [a]

include a in
omit [NumberField K] in
theorem pulled_char (u' : Spectrum.positive (fieldGroup D' η)) :
    IsCharacterOn₂ (fieldGroup D η) (extendZero u' ∘ e) := by
  let b : fieldGroup D η →ₜ* fieldGroup D' η :=
    ⟨(e.toMonoidHom.comp (fieldGroup D η).subtype).codRestrict _
      (fun z => (lies_iff a η _).mpr z.property),
      (e.continuous.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨n,ρ,t⟩ := zero_char u'
  exact ⟨n,ρ.comp b,funext fun z => congrFun t (b z)⟩

theorem continuous_zero (u : Spectrum.positive (fieldGroup D η)) :
    Continuous (extendZero u) := character_continuous (field_open _ _) (zero_char u) (zero_off u)

end Parameters
end ReturnComparison.Gaussian
