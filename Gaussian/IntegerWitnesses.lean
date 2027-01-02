import Gaussian.TiedEquivalence
import Gaussian.MovingOverlap

noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Lin.Sub
open ShtukaTheory ShtukaTheory.ModelOverPrimes
open Filter Scalars
open scoped Classical
namespace ScalarActions
variable {L : Lin} [World L] {A B : Zones L} {f g : L.Map Unit Unit}
    {U V W : L.Div} {x y : Qbar} {a b : ℕ → Qbar}

open AbelianMotives.BaseExistence₄ GaussianFoundations.Large
open MeasureTheory GaussianFoundations.Places
open GaussianFoundations.Integers (placesOver)
open GaussianFoundations.Motives (ae_liesOver ordAt)
open scoped ENNReal
variable {σ : GalQ}

open AbelianMotives Independent LanglandsGroupTheory

theorem finite_obstruction :
    ¬ Testable A B ↔
      ∃ s : Finset (ℕ → ℤ), (∀ t ∈ s, (integerDiag t).Admissible) ∧
      ∀ (P : Lin) (_ : World P) (e : Ext L P)
        (M : Mx (zonesMap A e)) (N : Mx (zonesMap B e)), ¬ shared M N s := by
  unfold Testable
  push Not
  rfl

theorem wrong_marking (p : Nat.Primes) (k : 5 ≤ p.val) :
    ∃ (C : Base) (Y : Zones C.L), IsAbsolute C.E.toCover ∧ ExactBase C ∧
      Y.primes = C.zones.primes ∧ Tied Y C.R.curve C.E.galois ∧
      (∃ T : Trial Y, Nonempty (Mx T.C)) ∧ ¬ Stable C.E.galois C.R.curve Y p ∧
      ¬ Testable C.zones Y := by
  obtain ⟨C,d,g,_,Y,m,t,u,j,_⟩ := absolute_separation p k
  exact ⟨C,Y,d,g,m,t,u,j,fun r => j (((exact_iff g t).mp r).2 p).2⟩

theorem fixed_failure (C : Base) :
    Testable C.zones C.zones ∧ ∃ (M N : Mx C.zones),
      ¬ Overlap M N ∧ Overlap (Window.odd.rule M) N := by
  obtain ⟨M,N,_,q,h⟩ := presentation_gap C.mx
  exact ⟨(same_operation C.mx C.tied C.tied).mpr ⟨C.mx,rfl⟩,M,N,q,h⟩

end ScalarActions
end ReturnComparison.Gaussian
