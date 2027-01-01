import Gaussian.InvertComparison

/-! The common Weil projection needs no surjectivity hypothesis
on the first side once the second side is onto. -/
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

open Filter
variable {e : D.Z ≃ₜ* D'.Z}

theorem automatic_onto (h : W.IsWeil) (q : Surjective φ')
    (l : ∀ z, W.gal (φ z) = D.gal z) (l' : ∀ z, W.gal (φ' z) = D'.gal z)
    (C : RationalComparison D D' e)
    (a : ∃ᶠ n in atTop, Correspondence D (towerAt n) ∧ Correspondence D' (towerAt n) ∧
      RankOne D D' φ φ' (towerAt n)) : Surjective φ := by
  have b : Over φ.toMonoidHom (φ'.toMonoidHom.comp e.toMonoidHom) := by
    intro z
    change W.gal (φ z) = W.gal (φ' (e z))
    rw [l,l',C.lies]
  obtain ⟨u,_,t⟩ := rigidity h b
    (a.mono fun _ j => (rank_iff_agrees h l l' C j.1 j.2.1).mp j.2.2)
  intro y
  obtain ⟨x,r⟩ := q (u * y * u⁻¹)
  obtain ⟨z,rfl⟩ := e.surjective x
  have f : φ' (e z) = u * φ z * u⁻¹ := t _
  exact ⟨z,mul_left_cancel (mul_right_cancel (f.symm.trans r))⟩

open GeneralLinearForms.MainStatements₂ (Langlands)
open GeneralLinearForms.Unique (Types St_weil)
variable (L : Langlands) (P : Parameters.Clock (original L).datum B)
    {ψ : L.Z →ₜ* W.W}

theorem one_side_preserves (h : W.IsWeil) (p : W.IsQuotient L ψ)
    (a : Correspondence D baseQ) (b : Correspondence (original L).datum baseQ)
    (o : GeneralLinearForms.Unique.Over P.γ) (u : DensePlaces S) (v : DensePlaces P)
    (s : St_weil) (j : CentralKernel.Separated (Der B)) :
    ∃ w : A ≃ₜ* B, CentralKernel.Preserves S.frobenius P.frobenius S.γ P.γ w :=
  one_side_compact S P a b o (original_types L P s h o p)
    (original_hilbert L P h o p) j u v (universal_tables S L P h p a b)

end WeilDescent
end ReturnComparison.Gaussian
