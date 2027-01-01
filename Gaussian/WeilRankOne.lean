import Gaussian.WeilObserved

/-! A comparison-map independent rank-one test for agreement on
the full idèle class group. The exceptional finite set may vary
with the character. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open LocalLanglandsTheory NumberField Function Filter
open WeilDeligneTheory
open CharactersWithLocalConditions (Fld Gal IsFrob exists_frob frob_pow)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate atPlace)
open GaussianFoundations.Ideles
open GaussianFoundations.Motives.Fields (layer)
open Parameters
open scoped Pointwise
variable {W : Candidate} {D D' : Datum} {k : Fld} [NumberField k]
    {φ : D.Z →ₜ* W.W} {φ' : D'.Z →ₜ* W.W}
variable {K : Type} [Field K] [NumberField K] {i : K →+* Qb} {e : D.Z ≃ₜ* D'.Z}

def RankOne (D D' : Datum) (φ : D.Z →ₜ* W.W) (φ' : D'.Z →ₜ* W.W) (i : K →+* Qb) : Prop :=
  ∀ χ : Class K →ₜ* Circle, ∀ᶠ v in cofinite, ∀ s : Test i, s.v = v →
    (χ (W.artin i (φ (s.value D).val)) : ℂ) = χ (W.artin i (φ' (s.value D').val))

omit [NumberField K] in
theorem on_sub (l : ∀ z, W.gal (φ z) = D.gal z) (i : K →+* Qb) (z : D.Z) :
    φ z ∈ W.sub i ↔ D.H i z := by
  rw [sub_iff,l]
  rfl

def subMap (l : ∀ z, W.gal (φ z) = D.gal z) (i : K →+* Qb) :
    fieldGroup D i →ₜ* W.sub i where
  toFun z := ⟨φ z.val,(on_sub l i _).mpr z.property⟩
  map_one' := Subtype.ext (map_one φ)
  map_mul' _ _ := Subtype.ext (map_mul φ _ _)
  continuous_toFun := (φ.continuous.comp continuous_subtype_val).subtype_mk _

def rankChar (h : W.IsWeil) (l : ∀ z, W.gal (φ z) = D.gal z) (i : K →+* Qb)
    (χ : Class K →ₜ* Circle) : Spectrum.positive (fieldGroup D i) :=
  let f := χ.comp ((recip h i).comp (subMap l i))
  ⟨fun x => (f x : ℂ),1,Automorphic.isChar_one_iff.mpr
    ⟨continuous_subtype_val.comp f.continuous,fun _ => Circle.norm_coe _,
      fun x y => by rw [map_mul,Circle.coe_mul]⟩⟩

theorem rankChar_val (h : W.IsWeil) (l : ∀ z, W.gal (φ z) = D.gal z)
    (χ : Class K →ₜ* Circle) (x : fieldGroup D i) :
    (rankChar h l i χ).val x = χ (W.artin i (φ x.val)) := rfl

end WeilDescent
end ReturnComparison.Gaussian
