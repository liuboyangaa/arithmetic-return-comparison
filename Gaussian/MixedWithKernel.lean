import Gaussian.DerivedProjection

/-! Mixed theorem for a prescribed first map. Once the data
are linked at finite places, all kernel and time conclusions follow. -/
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

theorem recover_projection (h : W.IsWeil) (p : W.IsQuotient L ψ)
    (l : ∀ z, W.gal (φ z) = D.gal z) (u : GeneralLinearForms.Unique.Over S.γ)
    {w : A ≃ₜ* B} (e : ∀ z, ψ (S.lift P w z) = φ z) : QuotientFacts S φ := by
  have k (z) : (original L).datum.gal (S.lift P w z) = D.gal z :=
    ((original_link L p).gal _).symm.trans ((congrArg W.gal (e z)).trans (l z))
  have r := pull_below (e := S.lift P w) k e (original_below L p)
  refine ⟨?_,?_,fun z => ⟨r z,in_all_fields h l z⟩,fun z => kernel_iff S u h l r,fun z => ?_⟩
  · intro y
    obtain ⟨x,q⟩ := p.onto y
    obtain ⟨z,rfl⟩ := (S.lift P w).surjective x
    exact ⟨z,(e z).symm.trans q⟩
  · have a : IsProperMap (fun z => ψ (S.lift P w z)) :=
      p.proper.comp (S.lift P w).toHomeomorph.isProperMap
    exact (funext e : (fun z => ψ (S.lift P w z)) = ⇑φ) ▸ a
  · have b := quotient_with_clock L h p P (S.lift P w z)
    rw [S.lifted] at b
    exact b.trans (congrArg (fun x => Ideles.pos (weight h x)) (e z))

theorem mixed_with_kernel (h : W.IsWeil) (p : W.IsQuotient L ψ)
    {f : overField D ⊥ →* overWeil W ⊥} (t : FiniteTied D f)
    (a : D.IsLanglands) (b : (original L).datum.IsLanglands)
    (o : GeneralLinearForms.Unique.Over P.γ) (v : DensePlaces P)
    (s : St_weil) (j : CentralKernel.Separated (Der B)) :
    QuotientFacts S (tiedMap t) ∧ ∃ w : A ≃ₜ* B, Canonical S P (tiedMap t) ψ w := by
  obtain ⟨w,k⟩ := calibrated_mixed S L P h p t a b o v s j
  have z := (inherit_all S P (of_laws (a _ baseQ)) (of_laws (b _ baseQ))
    (quotient_characters L P h p) v o).2.2.2
  exact ⟨recover_projection S L P h p (tiedMap_gal t) z k.exact,w,k⟩

end WeilDescent
end ReturnComparison.Gaussian
