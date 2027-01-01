import Gaussian.CompactRisk

/-! Zero loss has an exact return interpretation. -/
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
    {R : Realisation N Ω} {P : Lin} [World P]
    {f : Ext Ω P} {K : Cover (Θ.map (f.comp R.ext).weak) Y} {q : Y →ₜ* Z}


open GaussianFoundations.Large (Same)
variable {A : Zones Ω}


open ShtukaTheory (AlgebraicPrime)
open scoped ENNReal
variable {p : Nat.Primes} {B : Set AlgebraicPrime} {C : Zones P}

omit [Integers.Large L] [Sheaves L] [Places L] in
theorem risk_zero (R : Realisation N Ω) (γ : Z →ₜ* GalQ) (A : Zones Ω) (t : Test)
    (a : GalQ) :
    risk R γ A t a = 0 ↔ ∀ᵐ v, 0 < cut A t.p t.B v →
      ∃ z ∈ markedBand (Scalars.twisted γ a) t.p t.B, fixes R.ext N v z := by
  have n : 0 ≤ t.div A := A.div_nonneg (simple_oneOn t.p t.loc) (oneOn_nonneg _ _)
  have b : weight (t.div A) (misses R.ext N
      (markedBand (Scalars.twisted γ a) t.p t.B)) ≠ ⊤ := by
    apply ne_of_lt
    refine (measure_mono (subset_univ _)).trans_lt ?_
    rw [weight_total n]
    exact ENNReal.ofReal_lt_top
  rw [risk,ENNReal.toReal_eq_zero_iff,or_iff_left b]
  exact (ae_iff (μ := weight (t.div A)) (p := fun v =>
    ∃ z ∈ markedBand (Scalars.twisted γ a) t.p t.B, fixes R.ext N v z)).symm.trans weight_ae

theorem stable_risk (s : Spread Θ Θ.primes) (h : Conductors.Matches γ R.curve)
    (e : ∀ p, A.primes.ord p =ᵐ[volume] R.curve.ord p) (a : GalQ) :
    (∀ t : Test, risk R γ A t a = 0) ↔
      ∀ p, Stable (Scalars.twisted γ a) R.curve A p := by
  have k := conjugate_matches h (Scalars.twisted_eq γ a)
  constructor
  · intro n p
    exact below_stable k one_pos fun B l =>
      cut_recognition k s (e p) l ((risk_zero ..).mp (n ⟨p,B,l⟩))
  · intro j t
    obtain ⟨p,B,l⟩ := t
    apply (risk_zero ..).mpr
    have := Zeros.riemann Main.riemann
    have b := law_length h.arithmetic p
    have r := exact_row_periods s R p
    have m := (zone_criterion k A p (e p)).mp (j p)
    rw [← law_eq (e p),Values.ae_placesOver] at b r m
    filter_upwards [cut_eq A p l,b,r,m] with v d c q y x
    change 0 < cut A p B v at x
    rw [d] at x
    have o : mark A p v ∈ B := by
      by_contra z
      rw [indicator_of_notMem (show v ∉ mark A p ⁻¹' B from z)] at x
      exact lt_irrefl _ x
    rw [indicator_of_mem (show v ∈ mark A p ⁻¹' B from o)] at x
    obtain ⟨z,b',u⟩ := (c x).mem
    exact ⟨z,⟨u,_,frob_marks (y x).1 (first_of_realizes (y x) z b' u),o⟩,(q x z).mpr b'⟩

end Independent
end ReturnComparison.Gaussian
