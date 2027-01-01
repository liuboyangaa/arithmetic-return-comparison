import Gaussian.Clock

/-! The lifted map respects the exact Galois projections, the entire
central time splitting and the chosen cofinite observations. -/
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
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

namespace Clock
variable (S : Clock D G) (T : Clock D' H) {w : G ≃ₜ* H}

def lift (w : G ≃ₜ* H) : D.Z ≃ₜ* D'.Z :=
  S.f.trans ((ContinuousMulEquiv.mk'
    ((Homeomorph.refl Time).prodCongr w.toHomeomorph)
      (fun x y => Prod.ext rfl (map_mul w x.2 y.2))).trans T.f.symm)

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem lifted (w : G ≃ₜ* H) (z : D.Z) :
    T.f (S.lift T w z) = ((S.f z).1,w (S.f z).2) := T.f.apply_symm_apply _

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem over_gal (a : ∀ x, S.γ x = T.γ (w x)) (z : D.Z) :
    D'.gal (S.lift T w z) = D.gal z := by
  rw [← T.gal,← S.gal,S.lifted,a]

variable {A : Type} [Group A] [TopologicalSpace A]

def observe (ρ : D'.Z →ₜ* A) : H →ₜ* A :=
  ⟨ρ.toMonoidHom.comp (T.f.symm.toMonoidHom.comp (MonoidHom.inr _ _)),
    ρ.continuous.comp (T.f.symm.continuous.comp (continuous_const.prodMk continuous_id))⟩

omit [IsTopologicalGroup H] in
theorem conj {x y : D'.Z} (ρ : D'.Z →ₜ* A)
    (h : (T.f x).1 = (T.f y).1)
    (r : ∃ b, T.observe ρ (T.f x).2 = T.observe ρ (b * (T.f y).2 * b⁻¹)) :
    IsConj (ρ y) (ρ x) := by
  obtain ⟨b,e⟩ := r
  let a := T.f.symm (1,b)
  let u := T.f.symm ((T.f x).1,1)
  have l : u * T.f.symm (1,(T.f x).2) = x := T.f.injective (by simp [u])
  have k : u * T.f.symm (1,b * (T.f y).2 * b⁻¹) = a * y * a⁻¹ := by
    apply T.f.injective
    apply Prod.ext <;> simp [u,a,h]
  rw [isConj_iff]
  refine ⟨ρ a,?_⟩
  rw [← map_inv,← map_mul,← map_mul,← k,map_mul]
  refine Eq.trans ?_ (congrArg ρ l)
  exact (congrArg (ρ u * ·) e.symm).trans (map_mul _ _ _).symm

end Clock
end Parameters
end ReturnComparison.Gaussian
