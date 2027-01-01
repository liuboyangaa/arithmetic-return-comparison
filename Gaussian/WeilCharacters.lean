import Gaussian.WeilValues

/-! Rank-one traces can test equality in the idèle class group.
No assumption on the existence of named GL(1) packets is needed. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Ideles
open QuaternionForms QuaternionForms.Weil QuaternionForms.Weil.Numbers
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate PlaceOf atPlace)
open RamanujanSelberg (Pl)
open LocalLanglandsTheory NumberField Filter Topology Function
open scoped Pointwise ComplexConjugate
open Parameters Realization
variable {W : Candidate} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
  {Z Y : Type} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
  [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
  {F : Frames Z} {G : Frames Y} {θ : Z →ₜ* W.W} {ψ : Y →ₜ* W.W}
  {p : Nat.Primes} {v : Pl K} {m d : ℕ} {x : Z} {σ : GQ} {a : Class K}

theorem class_ext {a b : Class K}
    (e : ∀ χ : Class K →ₜ* Circle, (χ a : ℂ) = χ b) : a = b := by
  by_contra n
  obtain ⟨χ,h⟩ := HeckeCharacters₂.exists_char_class (a / b) (mt div_eq_one.mp n)
  exact h (by rw [map_div,show χ a = χ b from Subtype.ext (e χ),div_self'])

def in_weil (l : Linked F θ) (i : K →+* Qb) : fieldGroup F.datum i →ₜ* W.sub i where
  toFun z := ⟨θ z.val,(lies l i _).mpr z.property⟩
  map_one' := Subtype.ext (map_one θ)
  map_mul' _ _ := Subtype.ext (map_mul θ _ _)
  continuous_toFun := (θ.continuous.comp continuous_subtype_val).subtype_mk _

def valueChar (h : W.IsWeil) (l : Linked F θ) (i : K →+* Qb) (χ : Class K →ₜ* Circle) :
    Spectrum.positive (fieldGroup F.datum i) :=
  let f := χ.comp ((recip h i).comp (in_weil l i))
  ⟨fun x => (f x : ℂ),1,Automorphic.isChar_one_iff.mpr
    ⟨continuous_subtype_val.comp f.continuous,fun _ => Circle.norm_coe _,
      fun x y => by rw [map_mul,Circle.coe_mul]⟩⟩

theorem valueChar_apply (h : W.IsWeil) (l : Linked F θ)
    (χ : Class K →ₜ* Circle) (z : fieldGroup F.datum i) :
    (valueChar h l i χ).val z = χ (W.artin i (θ z.val)) := rfl

end WeilDescent
end ReturnComparison.Gaussian
