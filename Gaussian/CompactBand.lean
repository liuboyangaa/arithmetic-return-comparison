import Gaussian.CompactDescent

/-! A closed test on the full group with a compact Galois conjugator.
We can descend it even though the conjugator may vary on the top layer. -/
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

def band (γ : Z →ₜ* GalQ) (p : Nat.Primes) (U : Set GalQ) (w : GalQ) : Set Z :=
  {z | Z.pos z = Real.log p ∧ ∃ g : GalQ, (g * γ z * g⁻¹)⁻¹ * w ∈ U}

theorem band_compact (γ : Z →ₜ* GalQ) (p : Nat.Primes) {U : Set GalQ}
    (h : IsClosed U) (w : GalQ) : IsCompact (band γ p U w) := by
  let T : Set (Z × GalQ) := {a | (a.2 * γ a.1 * a.2⁻¹)⁻¹ * w ∈ U}
  have c : IsClosed T := h.preimage (f := fun a : Z × GalQ =>
    (a.2 * γ a.1 * a.2⁻¹)⁻¹ * w) (by fun_prop)
  have e : band γ p U w = (Z.pos ⁻¹' {Real.log p}) ∩ Prod.fst '' T := by
    ext z
    simp [T,band]
  rw [e]
  exact (Z.isCompact_preimage_pos isCompact_singleton).inter_right
    (isClosedMap_fst_of_compactSpace T c)

variable {P : Lin} [World P] [Sheaves P] [Places P] {ψ : Ext L P}
    {K : Cover (Θ.map ψ.weak) Y} {q : Y →ₜ* Z}

theorem fixes_above (i : Contains ψ N K)
    (a : ∀ y, LiesAbove ψ N K y (q y)) {v : P.Place} {y : Y}
    (m : y ∈ K.act.periods v) : fixes ψ N v (q y) := by
  intro ι _ X b
  rw [← (a y).2 ι X b]
  exact m ι _ (i b)

end Independent

end ReturnComparison.Gaussian
