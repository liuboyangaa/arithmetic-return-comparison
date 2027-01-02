import Gaussian.ProjectRead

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
open Twisted
namespace Map
variable (f : Map D B) {u : positive (fieldGroup D i)} {v : positive (fieldGroup D' i)}
  {e : f.datum.Z ≃ₜ* D'.Z}
variable (l : ∀ x, D'.gal (e x) = f.datum.gal x)

def cross (e : f.datum.Z ≃ₜ* D'.Z) : D.Z →ₜ* D'.Z :=
  ⟨e.toMonoidHom.comp f.π.toMonoidHom,e.continuous.comp f.π.continuous⟩

include l in
theorem cross_gal (x) : D'.gal (f.cross e x) = D.gal x := (l _).trans (f.gal x)

include l in
omit [NumberField K] in
theorem cross_field (i : K →+* Qb) (x) : f.cross e x ∈ fieldGroup D' i ↔ x ∈ fieldGroup D i :=
  (lies_iff l i (f.π x)).trans (f.subgroup i x)

include l in
omit [NumberField K] in
theorem cross_char (v : positive (fieldGroup D' i)) :
    IsCharacterOn₂ (fieldGroup D i) (extendZero v ∘ f.cross e) := by
  let b : fieldGroup D i →ₜ* fieldGroup D' i :=
    ⟨((f.cross e).toMonoidHom.comp (fieldGroup D i).subtype).codRestrict _
      (fun z => (f.cross_field l i _).mpr z.property),
      ((f.cross e).continuous.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨n,ρ,t⟩ := zero_char v
  exact ⟨n,ρ.comp b,funext fun z => congrFun t (b z)⟩

theorem branch_weight {x y : D.Z} (k : D.gal x = D.gal y) (ψ : GQ → ℂ)
    (j : D.Z ⧸ fieldGroup D i) :
    clipped (fieldGroup D i) (ψ ∘ galmap D) (Twisted.branch j x) =
    clipped (fieldGroup D i) (ψ ∘ galmap D) (Twisted.branch j y) := by
  have b : galmap D x = galmap D y := k
  simp only [clipped,at_field,comp_apply,Twisted.branch,map_mul,map_inv,b]

variable [Fintype (D.Z ⧸ fieldGroup D i)]

theorem cross_total (v : positive (fieldGroup D' i)) (ψ : GQ → ℂ) (x) (a : f.π x = 1) :
    total (fieldGroup D i) (galmap D) ψ (extendZero v ∘ f.cross e) x =
    total (fieldGroup D i) (galmap D) ψ (extendZero v ∘ f.cross e) 1 := by
  have k : D.gal x = D.gal 1 := by rw [← f.gal x,a,map_one,map_one]
  have b : f.cross e x = 1 := (congrArg e a).trans (map_one e)
  refine Finset.sum_congr rfl fun j _ => congrArg₂ (· * ·) (branch_weight k ψ j) ?_
  simp only [comp_apply,Twisted.branch,map_mul,map_inv,b,map_one]

end Map
end Reduction
end ReturnComparison.Gaussian
