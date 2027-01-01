import Gaussian.SourceLayers
import GaussianModel.Foundations.SlidingFunctions.Assembly.CommonExtension

/-! A simultaneous realization of exact marking and an absolute cover.
The source's construction at BaseExistence.Main is strengthened at
the cover choice and before the loss of small primes. -/
noncomputable section
namespace ReturnComparison.Gaussian
open AbelianMotives AbelianMotives.BaseExistence₄
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives
open GaussianFoundations.Integers (Cover Realisation placesOver)
open MeasureTheory Filter LanglandsGroupTheory
open ShtukaTheory ShtukaTheory.ModelOverPrimes
open Grand (Arith thetaCode matrices)
open Maass RankTwoForms.Planes
namespace Construction
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow}
    {γ : Z →ₜ* ShtukaTheory.GalQ} {c : GaussianFoundations.Curve L Z} {Zn : Zones L}
    {τ : Scale} {W : AllFields τ L}

theorem absolute_exact :
    ∃ B : Base, IsAbsolute B.E.toCover ∧ ExactBase B ∧
      ∃ (τ : Scale) (W : AllFields τ B.L), Supports B W := by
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
  exact ⟨B,abs,exact_base h,_,W,h⟩

end Construction

end ReturnComparison.Gaussian
