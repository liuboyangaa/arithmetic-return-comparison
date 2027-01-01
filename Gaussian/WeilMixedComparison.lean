import Gaussian.WeilMixed

/-! A comparison between the finite-support interface and a presentation
by actual local maps satisfying AtPrime. The hypotheses are asymmetric.
The rational uniqueness clause tests only centered labels. -/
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

variable {p : Nat.Primes} {n m d a b f : ℕ} {u v : W.W} {ζ : Qb}

open Realization
open RamanujanSelberg (Pl)
variable {Y : Type} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    {G : Frames Y} {ψ : Y →ₜ* W.W}

open GeneralLinearForms.MainStatements₂.LanglandsGroupUniqueness (Isogenous)
open GeneralLinearForms.Unique (Der)
variable {A B : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace A] [CompactSpace B] [TopologicalSpace.MetrizableSpace B]
    (S : Parameters.Clock D A) (T : Parameters.Clock G.datum B)

theorem mixed_comparison (h : W.IsWeil)
    (l : ∀ z, W.gal (φ z) = D.gal z) (q : Surjective φ)
    (t : Linked G ψ)
    (j : ∃ᶠ n in atTop, Supported D φ (towerAt n))
    (a : D.IsLanglands) (b : G.datum.IsLanglands)
    (m : Isogenous S.frobenius T.frobenius S.γ T.γ)
    (d : CentralKernel.Separated (Der B)) :
    ∃ w : A ≃ₜ* B, CentralKernel.Preserves S.frobenius T.frobenius S.γ T.γ w ∧
      (∀ z, ψ (S.lift T w z) = φ z) ∧
      (∀ (E : Type) [Field E] [NumberField E] (i : E →+* Qb)
        (n : ℕ) (ρ : Y → LocalLanglandsTheory.Mat n) (P : RamanujanSelberg.RealIsobaricSum E),
        G.datum.Attached i ρ P ↔ D.Attached i (ρ ∘ S.lift T w) P) ∧
      (∀ e : D.Z ≃ₜ* G.datum.Z, ((∀ z, ψ (e z) = φ z) ∧ CenteredLabels T e) ↔
        ∃ y : G.datum.Z, ψ y = 1 ∧ ∀ x, e x = y * S.lift T w x * y⁻¹) := by
  have iso := CentralKernel.original_isogeny.mp m
  obtain ⟨w,r,_⟩ := CentralKernel.lift iso d
  have c := S.of_keeps T (of_laws (a _ baseQ)) (of_laws (b _ baseQ)) r
  have l' : ∀ z, W.gal (ψ z) = G.datum.gal z := t.gal
  obtain ⟨g,p,C,k⟩ := correct_projection h q l l' c
    (j.mono fun n u => ⟨of_laws (a _ (towerAt n)),of_laws (b _ (towerAt n)),
      mixed_rank h t l (of_laws (a _ _)) (of_laws (b _ _)) u⟩)
  have y : adjust (S.lift T w) g = S.lift T (adjust w (S.f g).2) := by
    ext x
    rw [adjust_apply,lift_adjust]
  rw [y] at C k
  have f := preserves_adjust r ((S.gal g).trans p)
  exact ⟨_,f,k,fun E _ _ i _ _ _ => C.same_attached (of_laws (a E i)) (of_laws (b E i)),
    fun _ => orbit S T h q l l' (a _ baseQ) (b _ baseQ) iso d f k⟩

end WeilDescent
end ReturnComparison.Gaussian
