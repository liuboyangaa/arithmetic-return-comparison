import Gaussian.CutDescent
import Gaussian.ReadoutAfter

/-! The test set is compact in the full group before Galois projection.
Its existence over every clopen cut forces the independent mark. -/
noncomputable section
namespace ReturnComparison.Gaussian
open AbelianMotives AbelianMotives.BaseExistence₄
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives
open GaussianFoundations.Integers (Cover Realisation placesOver)
open MeasureTheory Filter LanglandsGroupTheory Topology
open ShtukaTheory.ModelOverPrimes
open Grand (Arith thetaCode matrices)
open Maass RankTwoForms.Planes
open GaussianFoundations.Motives.GaloisCurveConstruction
open GaussianFoundations.Galois
open GaussianFoundations.Integers.Absolute
namespace Independent
variable {L Ω : Lin} [World L] [World Ω] {Z Y : Flow} {Θ : Integers.Theta L}
    {N : Cover Θ Z} {φ : Ext L Ω} {J : Cover (Θ.map φ.weak) Y}
    {γ : Z →ₜ* ShtukaTheory.GalQ}

open Set
open ShtukaTheory (AlgebraicPrime)
variable {p : Nat.Primes} {B : Set AlgebraicPrime}

def markedBand (γ : Z →ₜ* GalQ) (p : Nat.Primes) (B : Set AlgebraicPrime) : Set Z :=
  {z | Z.pos z = Real.log p ∧ ∃ u, Marks p 1 (γ z) u ∧ u ∈ B}

theorem marked_compact (γ : Z →ₜ* GalQ) (p : Nat.Primes)
    (l : AlgebraicPrime.LocConst (· ∈ B)) : IsCompact (markedBand γ p B) :=
  (Z.isCompact_preimage_pos isCompact_singleton).inter_right
    ((compact_test p 1 l).isClosed.preimage γ.continuous)

theorem frob_marks {u : AlgebraicPrime} {g : GalQ} (e : u.p = p)
    (h : u.IsFrob g) : Marks p 1 g u := by
  have b : u.p.Prime := by rw [e]; exact p.property
  exact ⟨e,b,by simpa using (local_first b).mpr h⟩

variable [Sheaves Ω] [Places Ω] [Integers.Large L] [Sheaves L] [Places L]
    {R : Realisation N Ω} {A : Zones Ω}

theorem cut_recognition (h : Conductors.Matches γ R.curve) (s : Spread Θ Θ.primes)
    (e : A.primes.ord p =ᵐ[volume] R.curve.ord p) (l : AlgebraicPrime.LocConst (· ∈ B))
    (g : ∀ᵐ v, 0 < cut A p B v → ∃ z ∈ markedBand γ p B, fixes R.ext N v z) :
    cut A p B ≤ᵐ[volume] recoveredCut γ R.curve p 1 B := by
  obtain ⟨u,_,_,r⟩ := recovered_law h p
  have a := exact_row_periods s R p
  have b0 := recoveredCut_eq h one_pos r B
  rw [← law_eq e,Values.ae_placesOver] at r a
  filter_upwards [cut_eq A p l,g,r,a,e,b0] with v m k b q j d
  rw [d]
  have le : cut A p B v ≤ A.primes.ord p v := by
    rw [m,indicator]
    split
    · exact le_rfl
    · exact order_nonneg _ _
  by_cases z : 0 < cut A p B v
  · have t : 0 < A.primes.ord p v := by
      exact lt_of_lt_of_le z le
    obtain ⟨x,⟨w,f,i,n⟩,y⟩ := k z
    have l' := first_of_realizes (b t) x ((q t x).mp y) w
    have eq := marks_unique one_pos (frob_marks (b t).1 l') i
    rw [indicator_of_mem (show v ∈ u ⁻¹' B from show u v ∈ B from eq.symm ▸ n),← j]
    exact le
  · apply (not_lt.mp z).trans
    rw [indicator]
    split
    · rw [← j];exact order_nonneg _ _
    · exact le_rfl

end Independent

end ReturnComparison.Gaussian
