import Gaussian.CanonicalComparison

/-! A mixed result in the original two gln interfaces. The target
is a MainStatements₂.Langlands with an actual IsQuotient.
The source may use just the finite clauses of the all-fields tie. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GeneralLinearForms.Unique (Cpt Der Hilbert pre IsOpenNormal)
open GaussianFoundations
open GaussianFoundations.Motives (GalQ)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open LocalLanglandsTheory NumberField Function
open Parameters Realization OpenGroups
variable {W : Candidate} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
    {D D' : LocalLanglandsTheory.Datum} {A B : Cpt}
    (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
    {φ : D.Z →ₜ* W.W} {φ' : D'.Z →ₜ* W.W}

open GaussianFoundations.Zeros (URep)
open scoped Classical

open GeneralLinearForms.MainStatements₂ (Langlands)
open GeneralLinearForms.MainStatements₂.LanglandsGroupUniqueness (Isogenous)
open Filter
open GaussianFoundations.Motives.Fields (layer)
variable (L : Langlands) (P : Parameters.Clock (original L).datum B) {ψ : L.Z →ₜ* W.W}

theorem canonical_mixed (h : W.IsWeil)
    {u : overField D ⊥ →* overWeil W ⊥} (t : FiniteTied D u) (q : Surjective u)
    (p : W.IsQuotient L ψ) (r : Reference P)
    (a : D.IsLanglands) (b : (original L).datum.IsLanglands)
    (m : Isogenous S.frobenius P.frobenius S.γ P.γ)
    (j : CentralKernel.Separated (Der B)) :
    ∃ w : A ≃ₜ* B, Canonical S P (tiedMap t) ψ w := by
  obtain ⟨w,k,z,_⟩ := mixed_comparison S P h (tiedMap_gal t) (tiedMap_onto t q)
    (original_link L p) (Filter.Eventually.of_forall (fun n => tied_support t (GaussianFoundations.Motives.Fields.layer n))).frequently
    a b m j
  obtain ⟨o,y⟩ := reference_supplies P r j
  exact ⟨w,canonical_of_exact S P h (original_link L p).gal (original_below L p) o y j a b
    (S.of_keeps P (of_laws (a _ baseQ)) (of_laws (b _ baseQ)) k) z⟩

theorem canonical_quotients (M : Langlands) (R : Parameters.Clock (original M).datum A)
    {χ : M.Z →ₜ* W.W} (h : W.IsWeil)
    (n : W.IsQuotient M χ) (p : W.IsQuotient L ψ) (r : Reference P)
    (a : (original M).datum.IsLanglands) (b : (original L).datum.IsLanglands)
    (m : Isogenous R.frobenius P.frobenius R.γ P.γ)
    (j : CentralKernel.Separated (Der B)) :
    ∃ w : A ≃ₜ* B, Canonical R P χ ψ w := by
  obtain ⟨w,k,z,_⟩ := quotients M L R P h n p (fun E _ _ α => ⟨a E α,b E α⟩)
    (CentralKernel.original_isogeny.mp m) j
  obtain ⟨o,y⟩ := reference_supplies P r j
  exact ⟨w,canonical_of_exact R P h (original_link L p).gal (original_below L p) o y j a b
    (R.of_keeps P (of_laws (a _ baseQ)) (of_laws (b _ baseQ)) k) z⟩

end WeilDescent

end ReturnComparison.Gaussian
