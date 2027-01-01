import Gaussian.IndependentFields

/-! A chosen arithmetic matrix system acquires zones after extension.
The target is not required to carry a preferred sheaf structure. -/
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


theorem zone_extension (G : Arith L) :
    ∃ (P : Lin) (_ : World P) (_ : Integers.Large P) (f : Ext L P),
      Zoned (G.W.map f) := by
  let : Arith L := G
  obtain ⟨L₁, _, φ, -, large, copies⟩ := GaloisCurveConstruction.exists_large
    (thetaCode L).primes Integers.Large.swaps
  have := copies.saturated large.swaps
  let A₁ := Arith.map φ
  obtain ⟨Δ, h⟩ := exists_stages (matrices L₁)
  obtain ⟨L₂, _, ψ, swaps, z⟩ := h.exists_zoned large.swaps
  obtain ⟨L₃, _, χ, -, _, -⟩ := GaloisCurveConstruction.exists_large
    (ψ.weak.primes (thetaCode L₁).primes) swaps
  obtain ⟨Zn, mx, fits⟩ := z.map χ
  exact ⟨L₃, _, ‹_›, (χ.comp ψ).comp φ, Zn, mx, fits.primes, fits.part⟩

end Independent
end ReturnComparison.Gaussian
