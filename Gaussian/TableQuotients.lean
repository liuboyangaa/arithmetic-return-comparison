import Gaussian.SameTables
import Gaussian.DirectField
import Gaussian.CanonicalModels

/-! Comparing two quotients using a common rational compact trace
spectrum. No prescribed pair, isogeny or third model is required. -/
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

theorem tables_quotients (M : Langlands) (R : Parameters.Clock (original M).datum A)
    {χ : M.Z →ₜ* W.W} (h : W.IsWeil)
    (n : W.IsQuotient M χ) (p : W.IsQuotient L ψ)
    (a : (original M).datum.IsLanglands) (b : (original L).datum.IsLanglands)
    (o : GeneralLinearForms.Unique.Over R.γ) (q : GeneralLinearForms.Unique.Over P.γ)
    (u : DensePlaces R) (v : DensePlaces P) (e : tables R = tables P)
    (t : Types A) (j : CentralKernel.Separated (Der B)) :
    ∃ w : A ≃ₜ* B, Canonical R P χ ψ w := by
  have m := isogeny_tables R P (of_laws (a _ baseQ)) (of_laws (b _ baseQ))
    o q u v e t (original_hilbert M R h o n)
  obtain ⟨w,k,z,_⟩ := quotients M L R P h n p (fun E _ _ α => ⟨a E α,b E α⟩) m j
  exact ⟨w,canonical_of_exact R P h (original_link L p).gal (original_below L p) q
    (original_hilbert L P h q p) j a b
    (R.of_keeps P (of_laws (a _ baseQ)) (of_laws (b _ baseQ)) k) z⟩

end WeilDescent
end ReturnComparison.Gaussian
