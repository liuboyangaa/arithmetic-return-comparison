import Gaussian.WeilProjection
import Gaussian.OriginalIsogeny

/-! Comparison from the finite-place tie clauses, using the all-fields
isogeny predicate in its actual namespace. Both quotient maps are fixed
before constructing the comparison. -/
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

open GeneralLinearForms.MainStatements₂.LanglandsGroupUniqueness (Isogenous)
open GeneralLinearForms.Unique (Der)
variable {A B : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace A] [CompactSpace B] [TopologicalSpace.MetrizableSpace B]
    (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
    {u : overField D ⊥ →* overWeil W ⊥} {v : overField D' ⊥ →* overWeil W ⊥}

theorem tied_comparison (h : W.IsWeil)
    (s : FiniteTied D u) (t : FiniteTied D' v) (q : Surjective u)
    (a : D.IsLanglands) (b : D'.IsLanglands)
    (m : Isogenous S.frobenius T.frobenius S.γ T.γ)
    (d : CentralKernel.Separated (Der B)) :
    ∃ w : A ≃ₜ* B, CentralKernel.Preserves S.frobenius T.frobenius S.γ T.γ w ∧
      (∀ z, tiedMap t (S.lift T w z) = tiedMap s z) ∧
      (∀ (E : Type) [Field E] [NumberField E] (j : E →+* Qb)
        (n : ℕ) (ρ : D'.Z → LocalLanglandsTheory.Mat n) (Y : RamanujanSelberg.RealIsobaricSum E),
        D'.Attached j ρ Y ↔ D.Attached j (ρ ∘ S.lift T w) Y) ∧
      (∀ e : D.Z ≃ₜ* D'.Z, ((∀ z, tiedMap t (e z) = tiedMap s z) ∧ CenteredLabels T e) ↔
        ∃ y, tiedMap t y = 1 ∧ ∀ x, e x = y * S.lift T w x * y⁻¹) := by
  have iso := CentralKernel.original_isogeny.mp m
  obtain ⟨w,r,_⟩ := CentralKernel.lift iso d
  have c := S.of_keeps T (of_laws (a _ baseQ)) (of_laws (b _ baseQ)) r
  have l := tiedMap_gal s
  have l' := tiedMap_gal t
  have z := tiedMap_onto s q
  obtain ⟨g,p,C,j⟩ := correct_projection h z l l' c
    (Filter.Eventually.of_forall (fun n => ⟨of_laws (a _ (towerAt n)),of_laws (b _ (towerAt n)),
      tied_rank s t (GaussianFoundations.Motives.Fields.layer n)⟩)).frequently
  have y : adjust (S.lift T w) g = S.lift T (adjust w (S.f g).2) := by
    ext x
    rw [adjust_apply,lift_adjust]
  rw [y] at C j
  have f := preserves_adjust r ((S.gal g).trans p)
  exact ⟨_,f,j,fun E _ _ i _ _ _ => C.same_attached (of_laws (a E i)) (of_laws (b E i)),
    fun _ => orbit S T h z l l' (a _ baseQ) (b _ baseQ) iso d f j⟩

end WeilDescent
end ReturnComparison.Gaussian
