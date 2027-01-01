import Gaussian.IdealCut

/-! Backwards audit: on a constructed splitting, once the literal
rational divisors are fixed, the remaining fields of Fits are
equivalent to the entire first-return assertion. -/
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
open GaussianFoundations.Motives.Fields
open GaussianFoundations.Large (Same)
open NumberField
variable {n m : ℕ} {𝔭 : Ideles.Place (layer n)} {B : Base} {p : Nat.Primes}

variable {U : AllFields τ B.L} {A : Zones B.L}

theorem recovered_part (h : Supports B U) (𝔭 : Ideles.Place (layer n)) :
    order (U.splitting.part n 𝔭) =ᵐ[volume] recoveredCut B.E.galois B.R.curve
      (rational 𝔭) 1 (fibre 𝔭) := by
  have g : 0 ≤ overIdeal 𝔭 := Set.indicator_nonneg fun _ _ => zero_le_one
  have t := B.zones.div_nonneg (simple_overIdeal 𝔭) g
  have m := exact_base h (rational 𝔭)
  exact ((same_iff t (U.splitting.part_nonneg n 𝔭)).mp (h.1.part n 𝔭)).symm.trans
    (recovered_ideal m.2 m.1)

theorem fits_iff (h : Supports B U) :
    Fits U A ↔ (∀ p, A.primes.div p = U.splitting.div p) ∧
      ∀ p : Nat.Primes, Stable B.E.galois B.R.curve A p := by
  refine ⟨fun k => ⟨k.primes,fun p => (exact_all h k p).2⟩,?_⟩
  rintro ⟨l,s⟩
  refine ⟨l,fun n 𝔭 => ?_⟩
  have g : 0 ≤ overIdeal 𝔭 := Set.indicator_nonneg fun _ _ => zero_le_one
  apply (same_iff (A.div_nonneg (simple_overIdeal 𝔭) g)
    (U.splitting.part_nonneg n 𝔭)).mpr
  have e (p) := (congrArg order (l p)).eventuallyEq.trans (h.2.2 p)
  exact (recovered_ideal (s _) (e _)).trans (recovered_part h 𝔭).symm

end Construction

end ReturnComparison.Gaussian
