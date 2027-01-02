import Gaussian.TiedClock

/-! No assumed source clock, prescribed source surjection, or
fieldwise functoriality of the automorphic correspondences. -/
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
open GeneralLinearForms.Unique (Types St_weil)
open Filter
variable (L : Langlands) (P : Parameters.Clock (original L).datum B)
    {ψ : L.Z →ₜ* W.W}

theorem from_ties (f : D.Z ≃ₜ* Time × A) (h : W.IsWeil) (p : W.IsQuotient L ψ)
    {u : overField D ⊥ →* overWeil W ⊥} (t : FiniteTied D u)
    (a : Correspondence D baseQ) (b : Correspondence (original L).datum baseQ)
    (o : GeneralLinearForms.Unique.Over P.γ) (v : DensePlaces P)
    (s : St_weil) (j : CentralKernel.Separated (Der B)) :
    ∃ (R : Parameters.Clock D A) (w : A ≃ₜ* B),
      (∀ z, (R.f z).2 = (f z).2) ∧ QuotientFacts R (tiedMap t) ∧
      RationalComparison D (original L).datum (R.lift P w) ∧
      ∀ z, ψ (R.lift P w z) = tiedMap t z := by
  obtain ⟨R,_,k,_⟩ := tied_clock f h (original_link L p) t
  obtain ⟨q,w,c,m⟩ := rational_over_weil R L P h p (tiedMap_gal t)
    (Eventually.of_forall fun n => tied_lifts t (Motives.Fields.layer n)).frequently a b o v s j
  exact ⟨R,w,k,q,c,m⟩

theorem from_quotients (M : Langlands) [SecondCountableTopology M.Z]
    {χ : M.Z →ₜ* W.W} (h : W.IsWeil)
    (n : W.IsQuotient M χ) (p : W.IsQuotient L ψ)
    (a : Correspondence (original M).datum baseQ) (b : Correspondence (original L).datum baseQ)
    (o : GeneralLinearForms.Unique.Over P.γ) (v : DensePlaces P)
    (s : St_weil) (j : CentralKernel.Separated (Der B)) :
    ∃ (A : Cpt) (R : Parameters.Clock (original M).datum A) (w : A ≃ₜ* B),
      QuotientFacts R χ ∧ RationalComparison (original M).datum (original L).datum (R.lift P w) ∧
      ∀ z, ψ (R.lift P w z) = χ z := by
  obtain ⟨A,R,_⟩ := quotient_clock M h n
  have r := original_link M n
  obtain ⟨q,w,c,m⟩ := rational_over_weil R L P h p r.gal
    (Eventually.of_forall fun k => linked_lifts h r (towerAt k)).frequently a b o v s j
  exact ⟨A,R,w,q,c,m⟩

end WeilDescent
end ReturnComparison.Gaussian
