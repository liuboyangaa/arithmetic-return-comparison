import Gaussian.IntrinsicGap

/-! Exact logical price of scalar matching against an exact base.
Infinity cannot silently be dropped in this implication. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Lin.Sub
open GaussianFoundations.Places
open GaussianFoundations.Motives (ordAt HasOrder ae_ordAt ordAt_add ordAt_inf eq_of_ae_place continuous_ordAt)
open ShtukaTheory ShtukaTheory.ModelOverPrimes
open Filter MeasureTheory Topology
open scoped ENNReal
namespace Scalars
variable {L : Lin} [World L] {A B : Zones L} {f g : L.Map Unit Unit} {U V : L.Div}
variable [Sheaves L] [Places L] {w : L.Place} {u v : AlgebraicPrime}
variable {M : Mx A} {N : Mx B} {a : GalQ}
variable {Z : Flow} {γ δ : Z →ₜ* GalQ} {c : GaussianFoundations.Curve L Z}
open GaussianFoundations.Integers (placesOver)

def ArchAgreement (A B : Zones L) : Prop :=
  let r := rationalPrimeOfIndex 0
  A.D.ord r =ᵐ[volume] B.D.ord r ∧
    ∀ᵐ w ∂placesOver A.D r, A.pri (r,w) = B.pri (r,w)

theorem readings_split : SameReadings A B 1 ↔ ArchAgreement A B ∧
    ∀ p : Nat.Primes, A.primes.ord p =ᵐ[volume] B.primes.ord p ∧
      ∀ᵐ w ∂placesOver A.primes p, mark A p w = mark B p w := by
  have o (Y : Zones L) (p : Nat.Primes) :
      Y.D.ord (rationalPrimeOfIndex p) = Y.primes.ord p := by
    unfold PrimeDivisors.ord
    rw [Y.div_rpOf_eq_primes_div]
  constructor
  · intro h
    refine ⟨by simpa [ArchAgreement] using h (rationalPrimeOfIndex 0),fun p => ?_⟩
    rw [places_reindex]
    simpa only [mark,o,one_smul] using h (rationalPrimeOfIndex p)
  rintro ⟨h,k⟩ r
  rw [← rpOf_natOf_eq r]
  rcases natOf_spec r with e | l
  · rw [e]
    simpa only [ArchAgreement,one_smul] using h
  let p : Nat.Primes := ⟨_,l⟩
  have m := k p
  rw [places_reindex] at m
  change A.D.ord (rationalPrimeOfIndex p) =ᵐ[volume] B.D.ord (rationalPrimeOfIndex p) ∧ _
  rw [o,o]
  simpa only [mark,one_smul] using m

variable {C : AbelianMotives.Base} {Y : Zones C.L} {P : Mx Y}

theorem exact_price (h : ExactBase C) (k : Tied Y C.R.curve C.E.galois) :
    SeparateTests C.mx P ↔ ArchAgreement C.zones Y ∧
      ∀ p : Nat.Primes, Y.primes.ord p =ᵐ[volume] C.R.curve.ord p ∧
        Stable C.E.galois C.R.curve Y p := by
  constructor
  · intro s
    have y := (readings_split.mp ((tied_tests C.tied k).mp s)).1
    obtain ⟨_,e⟩ := simultaneous_height.mp s
    exact ⟨y,(base_aligned h k e).2⟩
  rintro ⟨arch,b⟩
  apply (tied_tests C.tied k).mpr
  refine readings_split.mpr ⟨arch,fun p => ⟨(h p).1.trans (b p).1.symm,?_⟩⟩
  rw [law_eq (h p).1]
  filter_upwards [(zone_criterion C.tied.isMatch _ p (h p).1).mp (h p).2,
    (zone_criterion k.isMatch _ p (b p).1).mp (b p).2] with w i j
  exact realizes_unique i j

end Scalars
end ReturnComparison.Gaussian
