import Gaussian.NativePowers
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent.Native
open GeneralLinearForms.Unique GaussianFoundations Function NumberField LocalLanglandsTheory
open Parameters Filter
open GaussianFoundations.Motives (GalQ)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open scoped Classical
variable {D D' : LocalLanglandsTheory.Datum} {A B : Cpt}
  (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
  {p : Nat.Primes} {σ : GQ} {x : A} {y : B} {f : A → ℂ} {g : B → ℂ}

open GaussianFoundations.Theta (pnorm_ratPrimes ratPrimes pnorm_rat)


open OpenGroups
theorem test_galois (h : CompleteTests D) (l : CompleteTests D')
    (χ : GQ → ℂ) (u : IsUnitaryRepCharacter χ) :
    SameFrobeniusEigenvalues S.frobenius T.frobenius (χ ∘ S.γ) (χ ∘ T.γ) := by
  obtain ⟨d,ρ,rfl⟩ := u
  apply (test_table S T h l ⟨d,ρ.comp S.γ,rfl⟩ ⟨d,ρ.comp T.γ,rfl⟩)
  apply Germ.coe_eq.mpr
  refine Eventually.of_forall fun s => ?_
  change tr ρ (S.γ (S.f (s.value D).1).2) = tr ρ (T.γ (T.f (s.value D').1).2)
  rw [S.gal,T.gal,projection,projection]


theorem test_isogeny (h : CompleteTests D) (l : CompleteTests D')
    (o : GeneralLinearForms.Unique.Over S.γ) (q : GeneralLinearForms.Unique.Over T.γ)
    (a : DensePlaces S) (b : DensePlaces T) (m : tables S = tables T)
    (t : Types A) (u : Hilbert A) :
    GeneralLinearForms.Unique.Isogenous S.frobenius T.frobenius S.γ T.γ := by
  have i : Alike S.frobenius T.frobenius :=
    ⟨test_gives S T h l a m.le,test_gives T S l h b m.ge⟩
  have k := same_theory _ A B { G := GalQ } _ _ _ _ galQ_generic o q i (test_galois S T h l)
  exact isogeny_theory _ A B { G := GalQ } _ _ _ _ galQ_generic i k t u

end WeilDescent.Native
end ReturnComparison.Gaussian
