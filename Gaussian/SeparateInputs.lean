import Gaussian.AutomaticTables
import Gaussian.WeilTypes

/-! The group comparison constructed from separate inputs on
the two Weil quotients. No relation between their characters is an
additional input. -/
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
open GeneralLinearForms.Unique (Over Types Lifts)
variable (L : Langlands) (P : Parameters.Clock (original L).datum B) {ψ : L.Z →ₜ* W.W}

open GeneralLinearForms.Unique (St_weil)

include P in
theorem quotient_characters (h : W.IsWeil) (p : W.IsQuotient L ψ) : FiniteCharacters B :=
  finite_characters P h (original_link L p).gal p.onto p.proper (original_below L p)

theorem quotient_tables (M : Langlands) (R : Parameters.Clock (original M).datum A)
    {χ : M.Z →ₜ* W.W} (h : W.IsWeil) (n : W.IsQuotient M χ) (p : W.IsQuotient L ψ)
    (a : Correspondence (original M).datum baseQ) (b : Correspondence (original L).datum baseQ) :
    tables R = tables P :=
  automatic_tables R P a b (quotient_characters M R h n) (quotient_characters L P h p)

theorem compare_quotients (M : Langlands) (R : Parameters.Clock (original M).datum A)
    {χ : M.Z →ₜ* W.W} (h : W.IsWeil)
    (n : W.IsQuotient M χ) (p : W.IsQuotient L ψ)
    (a : (original M).datum.IsLanglands) (b : (original L).datum.IsLanglands)
    (o : GeneralLinearForms.Unique.Over R.γ) (q : GeneralLinearForms.Unique.Over P.γ)
    (u : DensePlaces R) (v : DensePlaces P)
    (s : St_weil) (j : CentralKernel.Separated (Der B)) :
    ∃ w : A ≃ₜ* B, Canonical R P χ ψ w :=
  tables_quotients L P M R h n p a b o q u v
    (quotient_tables L P M R h n p (of_laws (a _ baseQ)) (of_laws (b _ baseQ)))
    (original_types M R s h o n) j

end WeilDescent
end ReturnComparison.Gaussian
