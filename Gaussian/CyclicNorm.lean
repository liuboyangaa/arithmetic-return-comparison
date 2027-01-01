import Gaussian.WeilCyclic

/-! Hilbert 90 for the idèle class group of a cyclic extension,
using exactly the original Weil axioms. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open NumberField Filter Topology Function GaussianFoundations.Ideles
open SteinbergRankThree (adeleMap₃ adeleMap_comp₂ continuous_adeleMap₄ adeleMap_algebraMap₆)
open Maass.Legs.ReciprocityClassField.ClassField (both ext_both adeleMap_both₂ both_self
  exists_classMap arch_adeleMap₃ ev_adeleMap_eq_one_iff)
open GeneralLinearForms.MainStatements₂.Weil2
open GaussianFoundations.Motives (Qbar GalQ)
variable {E F K : Type} [Field E] [NumberField E] [Field F] [NumberField F]
    [Field K] [NumberField K] {W : Candidate}

variable {i : F →+* Qbar} {u v w : W.W}


open scoped Classical
variable [Algebra E F]

theorem cyclic_norm [IsGalois E F] (h : W.IsWeil) {τ : Gal(F/E)}
    (g : ∀ σ, σ ∈ Submonoid.powers τ) {c : Class F}
    (n : ∏ σ : Gal(F/E), inc (σ : F →+* F) c = 1) :
    ∃ x, x / inc (τ : F →+* F) x = c := by
  let j := (IsAlgClosed.lift : F →ₐ[ℚ] Qbar).toRingHom
  obtain ⟨w,a,rfl⟩ := (h.abelian _ j).onto c
  apply cyclic_image (i := j) (u := w) h g
  refine ⟨sub_comp _ a,inc_inj (F := F) ?_⟩
  rw [galois_product h a,map_one]
  exact n

end WeilDescent
end ReturnComparison.Gaussian
