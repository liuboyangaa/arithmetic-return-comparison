import Gaussian.RecognizeBand

/-! A returned lift with the required prime on the larger space is
sufficient. Transporting a full realization is unnecessary. -/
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
variable [Sheaves Ω] [Places Ω] [Integers.Large L] [Sheaves L] [Places L]
    {R : Realisation N Ω} {P : Lin} [World P] [Sheaves P] [Places P] [Integers.Large P]
    {f : Ext Ω P} {K : Cover (Θ.map (f.comp R.ext).weak) Y} {q : Y →ₜ* Z}

variable {A : Zones Ω} {p : Nat.Primes} {B : Set ShtukaTheory.AlgebraicPrime}

omit [Integers.Large L] [Sheaves L] [Places L] [Integers.Large P] in
theorem upper_cut (i : Contains (f.comp R.ext) N K)
    (a : ∀ y, LiesAbove (f.comp R.ext) N K y (q y))
    (l : ShtukaTheory.AlgebraicPrime.LocConst (· ∈ B))
    (j : ∀ᵐ v ∂placesOver (zonesMap A f).primes p, ∃ y ∈ K.act.periods v,
      Y.pos y = Real.log p ∧ (mark (zonesMap A f) p v).IsFrob (γ (q y))) :
    ∀ᵐ v, 0 < cut (zonesMap A f) p B v →
      ∃ z ∈ markedBand γ p B, fixes (f.comp R.ext) N v z := by
  rw [Values.ae_placesOver] at j
  filter_upwards [cut_eq (zonesMap A f) p l,j] with v b k h
  rw [b] at h
  have m : mark (zonesMap A f) p v ∈ B := by
    by_contra t
    rw [indicator_of_notMem (show v ∉ mark (zonesMap A f) p ⁻¹' B from t)] at h
    exact lt_irrefl _ h
  rw [indicator_of_mem (show v ∈ mark (zonesMap A f) p ⁻¹' B from m)] at h
  obtain ⟨y,r,u,t⟩ := k h
  exact ⟨_,⟨(a y).1.trans u,_,frob_marks (mark_prime _ _ _) t,m⟩,fixes_above i a r⟩

omit [Integers.Large P] in
theorem returns_down (s : Spread Θ Θ.primes) (h : Conductors.Matches γ R.curve)
    (e : A.primes.ord p =ᵐ[volume] R.curve.ord p)
    (i : Contains (f.comp R.ext) N K)
    (a : ∀ y, LiesAbove (f.comp R.ext) N K y (q y))
    (j : ∀ᵐ v ∂placesOver (zonesMap A f).primes p, ∃ y ∈ K.act.periods v,
      Y.pos y = Real.log p ∧ (mark (zonesMap A f) p v).IsFrob (γ (q y))) :
    Stable γ R.curve A p :=
  below_stable h one_pos fun _B l => cut_recognition h s e l
    (cut_descent f (marked_compact γ p l) l (upper_cut i a l j))

end Independent

end ReturnComparison.Gaussian
