import Gaussian.ProjectTests

/-! Triviality on the kernel can be certified by trace at the identity.
No choice of a descended representation is part of this condition. -/

noncomputable section
namespace ReturnComparison.Gaussian
namespace Reduction
open GeneralLinearForms.Unique GaussianFoundations Function Set Filter Topology
open LocalLanglandsTheory Parameters Spectrum
open GaussianFoundations.Motives (GalQ)
open WeilDescent WeilDescent.Native
open scoped Classical
variable {D D' : LocalLanglandsTheory.Datum} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
  {A B : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [Group B] [TopologicalSpace B] [IsTopologicalGroup B]

omit [IsTopologicalGroup A] [IsTopologicalGroup B] in
theorem char_iff (q : A →ₜ* B) (p : IsOpenMap q) (h : Surjective q)
    (χ : positive A) :
    (∀ x, q x = 1 → χ.val x = χ.val 1) ↔
      ∃ ψ : positive B, ∀ x, ψ.val (q x) = χ.val x := by
  constructor
  · obtain ⟨n,ρ,rfl⟩ := exists_rep χ
    intro a
    have t (x : A) (e : q x = 1) : ρ x = 1 := by
      apply eq_one_of_trace
      have b := a _ e
      change (ρ x).val.trace = (ρ 1).val.trace at b
      simpa using b
    have onto := h
    choose s v using onto
    have y (a b : A) (k : q a = q b) : ρ a = ρ b := by
      have r := t (a*b⁻¹) (by rw [map_mul,map_inv,k,mul_inv_cancel])
      rwa [map_mul,map_inv,mul_inv_eq_one] at r
    let ψ := MonoidHom.mk' (fun x => ρ (s x)) (fun x z =>
      (y (s (x*z)) (s x * s z) (by rw [v,map_mul,v,v])).trans (map_mul ρ _ _))
    have m (g) : ψ (q g) = ρ g := y _ _ (v _)
    have c : Continuous ψ := (p.isQuotientMap q.continuous h).continuous_iff.mpr
      (ρ.continuous.congr fun g => (m g).symm)
    exact ⟨of_rep ⟨ψ,c⟩,fun g => congrArg (fun u => u.val.trace) (m g)⟩
  · rintro ⟨ψ,k⟩ x e
    rw [← k,← k,e,map_one]

namespace Map
variable (f : Map D B)

def field (i : K →+* Qb) : fieldGroup D i →ₜ* fieldGroup f.datum i where
  toFun x := ⟨f.π x,(f.subgroup i _).mpr x.property⟩
  map_one' := Subtype.ext (map_one f.π)
  map_mul' _ _ := Subtype.ext (map_mul f.π _ _)
  continuous_toFun := (f.π.continuous.comp continuous_subtype_val).subtype_mk _

omit [NumberField K] in
theorem onto_field (i : K →+* Qb) : Surjective (f.field i) := by
  rintro ⟨y,h⟩
  obtain ⟨x,rfl⟩ := f.surj y
  exact ⟨⟨x,(f.subgroup i _).mp h⟩,rfl⟩

theorem open_field (i : K →+* Qb) (p : IsOpenMap f.π) :
    IsOpenMap (f.field i) := by
  intro U h
  have e : f.field i '' U = Subtype.val ⁻¹' (f.π '' (Subtype.val '' U)) := by
    ext x
    constructor
    · rintro ⟨u,a,rfl⟩
      exact ⟨u,⟨u,a,rfl⟩,rfl⟩
    · rintro ⟨_,⟨u,a,rfl⟩,j⟩
      exact ⟨u,a,Subtype.ext j⟩
  rw [e]
  exact (p _ ((field_open D i).isOpenMap_subtype_val U h)).preimage continuous_subtype_val

end Map
end Reduction
end ReturnComparison.Gaussian
