import Gaussian.AbsoluteExact

/-! Every individual source-layer part is a cut at its unique
rational prime. This also applies in residue characteristics 2 and 3. -/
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

def fibre (𝔭 : Ideles.Place (layer n)) := {u : AlgebraicPrime | Lies u 𝔭}

theorem clopen_fibre (𝔭 : Ideles.Place (layer n)) :
    AlgebraicPrime.LocConst (· ∈ fibre 𝔭) := by
  refine (locConst_below n).imp fun H h g l u => ?_
  have b (v : AlgebraicPrime) : v ∈ fibre 𝔭 ↔ below n v = .inr 𝔭 :=
    (show below n v = .inr 𝔭 ↔ Lies v 𝔭 from below_eq_iff).symm
  apply propext
  change g • u ∈ fibre 𝔭 ↔ u ∈ fibre 𝔭
  rw [b,b,h g l u]

def rational (𝔭 : Ideles.Place (layer n)) : Nat.Primes :=
  ⟨(up n (.inr 𝔭)).p,(show Lies (up n (.inr 𝔭)) 𝔭 from
    below_eq_iff.mp (below_up (.inr 𝔭 : LayerPlace₂ n))).1⟩

theorem lies_over {v : AlgebraicPrime} (l : Lies v 𝔭) : v.p = rational 𝔭 :=
  p_eq_of_below ((show below n v = .inr 𝔭 from below_eq_iff.mpr l).trans
    (below_up _).symm)

theorem ideal_cut (𝔭 : Ideles.Place (layer n)) :
    overIdeal 𝔭 = oneOn (rational 𝔭) (fibre 𝔭) := by
  have e : {u : AlgebraicPrime | u.p = (rational 𝔭).val} ∩ fibre 𝔭 = fibre 𝔭 :=
    Set.inter_eq_right.mpr fun _ h => lies_over h
  rw [oneOn,e]
  rfl

theorem recovered_ideal {A : Zones B.L} (h : Stable B.E.galois B.R.curve A (rational 𝔭))
    (o : A.primes.ord (rational 𝔭) =ᵐ[volume] B.R.curve.ord (rational 𝔭)) :
    order (A.div (overIdeal 𝔭)) =ᵐ[volume] recoveredCut B.E.galois B.R.curve
      (rational 𝔭) 1 (fibre 𝔭) := by
  rw [ideal_cut]
  exact stable_cuts B.tied.isMatch o h one_pos (clopen_fibre 𝔭)

end Construction

end ReturnComparison.Gaussian
