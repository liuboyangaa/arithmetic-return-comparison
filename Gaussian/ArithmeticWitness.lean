import Gaussian.AbsoluteExact
import Gaussian.FiniteSeparation

/-! Retain the full arithmetic presentation in the absolute
construction. This also tests non-vacuity of uniform separation. -/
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
open Construction
theorem absolute_arithmetic :
    ∃ B : Base, IsAbsolute B.E.toCover ∧ ExactBase B ∧
      ∃ G : Arith B.L, Supports B G.W := by
  obtain ⟨L₀,_,A,zoned,_,curve,s⟩ := exists_zoned_saturated_hasCurve_spread
  obtain ⟨N,frob⟩ := exists_atPrimes curve
  obtain ⟨Θ,F,same,spread,ground,ext⟩ := FiniteCoverTheory.Join.exists_spread_ground s
    (frob.trueFrobenius A.primes_eq)
  obtain ⟨Y,M,pack⟩ := ground.finally_packets
  obtain ⟨Z,J,closure⟩ := CountablyMany.exists_absolute (thetaCode L₀)
  obtain ⟨q,restr⟩ := GaloisCurveConstruction.exists_restricts J N (closure.le N)
  obtain ⟨E,m,g⟩ := ext J restr
  have abs : IsAbsolute E.toCover := by
    unfold IsAbsolute
    rw [m,same.field]
    exact closure
  have below : M.field ≤ E.toCover.field := by
    rw [m]
    exact closure.le (same.symm.cover M)
  obtain ⟨L,_,_,R,_⟩ := RankTwoForms.exists_saturated_realisation E.toCover Set.countable_empty
  let W := (matrices L₀).map R.ext
  obtain ⟨V,⟨mx⟩,k⟩ := zoned.map R.ext
  have a : AtPrimes W.splitting (fun v => R.curve.stab v) E.galois := by
    unfold W
    rw [g,Maass.AllFields.splitting_map]
    clear k W abs below
    generalize E.toCover = P at R m
    subst m
    exact frob.realise restr same R
  have o (p : Nat.Primes) : order (W.splitting.div p) =ᵐ[volume] R.curve.ord p := by
    have e : W.splitting.div p = (R.ext.weak.primes (thetaCode L₀).primes).div p := by
      unfold W
      rw [Maass.AllFields.splitting_map,thetaCode,A.primes_eq]
      rfl
    exact (congrArg order e).eventuallyEq.trans (ord_eq_of_spread s same R p)
  have t : Tied V R.curve E.galois := by
    refine ⟨SlidingFunctions.Curves.matches_galois spread E R,E.surjective,
      fun p _ => (congrArg order (k.primes p)).eventuallyEq.trans (o p),fun p _ => ?_⟩
    filter_upwards [from_layers k a p] with x f v u z l b
    exact ⟨_,f v u z l b,by simp⟩
  let B : Base := { L₀, Θ, F, ground, spread, Z, E, packets := pack Z E below, L, R, zones := V, mx, tied := t }
  have h : Supports B W := ⟨k,a,o⟩
  exact ⟨B,abs,exact_base h,Arith.map R.ext,h⟩

theorem absolute_finite_fit : ∃ B : Base, IsAbsolute B.E.toCover ∧ ExactBase B ∧
    FiniteFit B.zones ∧ ∃ G : Arith B.L, Supports B G.W := by
  obtain ⟨B,j,e,G,h⟩ := absolute_arithmetic
  refine ⟨B,j,e,(base_test B).mpr ⟨?_,e⟩,G,h⟩
  refine ⟨B.L,_,Ext.id B.L,G,Eventually.of_forall fun p => ?_⟩
  rw [Ext.id_div,G.primes_eq,h.1.primes]
  exact Same.refl _

end Independent
end ReturnComparison.Gaussian
