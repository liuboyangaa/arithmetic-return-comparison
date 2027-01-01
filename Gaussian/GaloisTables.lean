import Gaussian.TablePowers
import Gaussian.CompactInputs
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GeneralLinearForms.Unique GaussianFoundations Function NumberField LocalLanglandsTheory
open Parameters Filter
open GaussianFoundations.Motives (GalQ)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open scoped Classical
variable {D D' : LocalLanglandsTheory.Datum} {A B : Cpt}
  (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
  {p : Nat.Primes} {σ : GQ} {x : A} {y : B} {f : A → ℂ} {g : B → ℂ}

open OpenGroups
theorem automatic_galois (h : Correspondence D baseQ) (l : Correspondence D' baseQ)
    (χ : GQ → ℂ) (u : IsUnitaryRepCharacter χ) :
    SameFrobeniusEigenvalues S.frobenius T.frobenius (χ ∘ S.γ) (χ ∘ T.γ) := by
  obtain ⟨d,ρ,rfl⟩ := u
  apply (table_iff S T h l ⟨d,ρ.comp S.γ,rfl⟩ ⟨d,ρ.comp T.γ,rfl⟩).mp
  apply Germ.coe_eq.mpr
  refine Eventually.of_forall fun s => ?_
  change tr ρ (S.γ (S.f (s.value D).1).2) = tr ρ (T.γ (T.f (s.value D').1).2)
  rw [S.gal,T.gal,projection,projection]

def DensePlaces (S : Parameters.Clock D A) : Prop :=
  ∀ O : Set A, IsOpen O → O.Nonempty → ∃ᶠ p in cofinite, ∃ x ∈ O, S.frobenius p x

theorem gives_iff (h : Correspondence D baseQ) (l : Correspondence D' baseQ) :
    Gives S.frobenius T.frobenius ↔ DensePlaces S ∧ tables S ⊆ tables T := by
  constructor
  · rintro ⟨c,u⟩
    refine ⟨c.2,?_⟩
    rintro _ ⟨a,b,rfl⟩
    obtain ⟨d,e,x⟩ := u _ b
    exact ⟨d,e,((table_iff S T h l b e).2 x).symm⟩
  · rintro ⟨c,u⟩
    refine ⟨⟨Eventually.of_forall (frobenius_nonempty S),c⟩,fun a b => ?_⟩
    obtain ⟨d,e,x⟩ := u ⟨a,b,rfl⟩
    exact ⟨d,e,(table_iff S T h l b e).1 x.symm⟩

theorem alike_iff (h : Correspondence D baseQ) (l : Correspondence D' baseQ) :
    Alike S.frobenius T.frobenius ↔
      DensePlaces S ∧ DensePlaces T ∧ tables S = tables T := by
  rw [GeneralLinearForms.Unique.Alike,gives_iff S T h l,gives_iff T S l h,Set.Subset.antisymm_iff]
  tauto

end WeilDescent
end ReturnComparison.Gaussian
