import Gaussian.Calibrated

/-! A prescribed Weil quotient on both sides with only one
connectedness, density and central separation test. -/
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

theorem calibrated_quotients (M : Langlands) (R : Parameters.Clock (original M).datum A)
    {χ : M.Z →ₜ* W.W} (h : W.IsWeil)
    (n : W.IsQuotient M χ) (p : W.IsQuotient L ψ)
    (a : (original M).datum.IsLanglands) (b : (original L).datum.IsLanglands)
    (o : GeneralLinearForms.Unique.Over P.γ) (v : DensePlaces P)
    (s : St_weil) (j : CentralKernel.Separated (Der B)) :
    ∃ w : A ≃ₜ* B, Canonical R P χ ψ w := by
  obtain ⟨w,k⟩ := one_side_preserves R L P h p (of_laws (a _ baseQ))
    (of_laws (b _ baseQ)) o
    (calibrated_density R L P h p (of_laws (a _ baseQ)) (of_laws (b _ baseQ)) v) v s j
  obtain ⟨e,d,z⟩ := fix_quotient R P h (original_link M n) (original_link L p) n.onto
    (of_laws (a _ baseQ)) (of_laws (b _ baseQ)) k
    (Eventually.of_forall (fun i =>
      ⟨of_laws (a _ (towerAt i)),of_laws (b _ (towerAt i))⟩)).frequently
  exact ⟨e,canonical_of_exact R P h (original_link L p).gal (original_below L p)
    o (original_hilbert L P h o p) j a b
    (R.of_keeps P (of_laws (a _ baseQ)) (of_laws (b _ baseQ)) d) z⟩

end WeilDescent
end ReturnComparison.Gaussian
