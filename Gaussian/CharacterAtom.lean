import Gaussian.DeterminantMatch

/-! The positive semiring detects indecomposable characters.
Inflation along a split projection preserves them. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GeneralLinearForms.Unique GaussianFoundations NumberField Function LocalLanglandsTheory Filter
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open Parameters Spectrum
open ModelCorollaries.Statement (Rep)
open scoped Classical
variable {W : Candidate} {D D' : LocalLanglandsTheory.Datum} {A B : Cpt}
  (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
  {φ : D.Z →ₜ* W.W} {n d : ℕ}
  {G : Type} [Group G] [TopologicalSpace G]

open GeneralLinearForms.Unique (s_char IrrOn)
open Twisted
def Atom (χ : positive G) : Prop :=
  χ ≠ 0 ∧ ∀ u v, χ = u + v → u = 0 ∨ v = 0

def pullChar {H : Type} [Group H] [TopologicalSpace H] (p : H →ₜ* G) :
    positive G →+* positive H where
  toFun χ := ⟨χ.val ∘ p,by
    obtain ⟨n,ρ,rfl⟩ := exists_rep χ
    exact (of_rep (ρ.comp p)).property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem at_one_zero (χ : positive G) : χ.val 1 = 0 ↔ χ = 0 := by
  refine ⟨?_,fun h => by rw [h];rfl⟩
  obtain ⟨n,ρ,rfl⟩ := exists_rep χ
  change (ρ 1).val.trace = 0 → _
  simp only [map_one,Submonoid.coe_one,Matrix.trace_one,Fintype.card_fin,Nat.cast_eq_zero]
  rintro rfl
  apply Subtype.ext
  funext x
  change (ρ x).val.trace = 0
  simp [Matrix.trace]

theorem atom_iff (ρ : Rep A n) :
    Atom (of_rep ρ) ↔ GeneralLinearForms.Unique.IrrOn Set.univ ρ := by
  rw [(s_char A).2.1 n ρ]
  have b : of_rep ρ ≠ 0 ↔ 0 < n := by
    rw [ne_eq,← at_one_zero]
    change (ρ 1).val.trace ≠ 0 ↔ _
    simp [Nat.pos_iff_ne_zero]
  constructor
  · rintro ⟨u,v⟩
    refine ⟨b.mp u,fun f g h k e => ?_⟩
    exact (v ⟨f,positive_iff.mp h⟩ ⟨g,positive_iff.mp k⟩ (Subtype.ext e)).imp
      (congrArg Subtype.val) (congrArg Subtype.val)
  · rintro ⟨u,v⟩
    exact ⟨b.mpr u,fun f g e =>
      (v _ _ (positive_iff.mpr f.property) (positive_iff.mpr g.property)
        (congrArg Subtype.val e)).imp Subtype.ext Subtype.ext⟩

end WeilDescent
end ReturnComparison.Gaussian
