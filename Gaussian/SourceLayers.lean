import Gaussian.Domination
import Gaussian.Stability
import Motives.AbelianVarieties.BaseExistence.ExtensionWithZones
import Motives.AbelianVarieties.BaseExistence.Transfer

/-! Uniformity over every zone family fitting this splitting, before the
weak Tied conclusion and without assuming independent mark stability. -/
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

theorem from_layers (k : Fits W Zn)
    (a : AtPrimes (Z := Z) W.splitting (fun v => c.stab v) γ) (p : Nat.Primes) :
    Stable γ c Zn p := by
  filter_upwards [k.ae_selects_prime_eq_of_fits p,(Integers.placesOver_ac ..).ae_le
    (a.isFrob p)] with v r h u s z m e
  exact h u (r u s).1 (r u s).2 z m e

def Supports (B : Base) {τ : Scale} (W : AllFields τ B.L) : Prop :=
  Fits W B.zones ∧ AtPrimes W.splitting (fun v => B.R.curve.stab v) B.E.galois ∧
    ∀ p : Nat.Primes, order (W.splitting.div p) =ᵐ[volume] B.R.curve.ord p

theorem exact_all {B : Base} {W : AllFields τ B.L} (h : Supports B W)
    {Zn : Zones B.L} (k : Fits W Zn) (p : Nat.Primes) :
    Zn.primes.ord p =ᵐ[volume] B.R.curve.ord p ∧ Stable B.E.galois B.R.curve Zn p :=
  ⟨(congrArg order (k.primes p)).eventuallyEq.trans (h.2.2 p),from_layers k h.2.1 p⟩

theorem exact_base {B : Base} {W : AllFields τ B.L} (h : Supports B W) : ExactBase B :=
  exact_all h h.1

end Construction

end ReturnComparison.Gaussian
