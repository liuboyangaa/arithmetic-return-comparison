import Gaussian.GaloisTables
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

theorem galQ_generic : Generic GalQ :=
  s_generic { G := GalQ } (s_kummer s_value)

theorem same_tables (h : Correspondence D baseQ) (l : Correspondence D' baseQ)
    (o : GeneralLinearForms.Unique.Over S.γ) (q : GeneralLinearForms.Unique.Over T.γ)
    (a : DensePlaces S) (b : DensePlaces T) (m : tables S = tables T) :
    GeneralLinearForms.Unique.Same S.frobenius T.frobenius S.γ T.γ :=
  same_theory _ A B { G := GalQ } _ _ _ _ galQ_generic o q
    ((alike_iff S T h l).mpr ⟨a,b,m⟩) (automatic_galois S T h l)

theorem isogeny_tables (h : Correspondence D baseQ) (l : Correspondence D' baseQ)
    (o : GeneralLinearForms.Unique.Over S.γ) (q : GeneralLinearForms.Unique.Over T.γ)
    (a : DensePlaces S) (b : DensePlaces T) (m : tables S = tables T)
    (t : Types A) (u : Hilbert A) :
    GeneralLinearForms.Unique.Isogenous S.frobenius T.frobenius S.γ T.γ :=
  isogeny_theory _ A B { G := GalQ } _ _ _ _ galQ_generic
    ((alike_iff S T h l).mpr ⟨a,b,m⟩) (same_tables S T h l o q a b m) t u

end WeilDescent
end ReturnComparison.Gaussian
