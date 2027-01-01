import Gaussian.ContinuousAbove
import Gaussian.ExactRow

/-! At the absolute cover in the larger world every rational return
of the base theta lifts, even for the small and ramified primes. -/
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

variable [Sheaves Ω] [Places Ω] [Integers.Large Ω]
    {Ψ : Integers.Theta Ω} {K : Cover Ψ Y}

theorem lift_steps (k : Periods Ψ) (K : Cover Ψ Y) (p : Nat.Primes) :
    ∀ᵐ v ∂placesOver Ψ.primes p, ∃ y ∈ K.act.periods v, Y.pos y = Real.log p := by
  obtain ⟨q,r⟩ := exists_restricts K Ψ.cover K.le
  filter_upwards [k p] with v f
  obtain ⟨t,m,h⟩ := (f (Real.log p)).mpr (AddSubgroup.mem_zmultiples _)
  obtain ⟨y,l,rfl⟩ := r.lift m
  exact ⟨y,l,(q.pos_hom y).symm.trans h⟩

theorem true_readout (c : IsAbsolute K)
    {M : Cover Ψ (.prod ShtukaTheory.GalQ)} (a : TrueFrobenius M) :
    ∃ t, Restricts K M t ∧ CoversGal K ((Flow.snd ShtukaTheory.GalQ).comp t.hom) := by
  obtain ⟨q,r⟩ := exists_restricts K M (c.le M)
  obtain ⟨_,_,_,_,⟨R⟩⟩ := Integers.CoversAreCurves.out K
  exact ⟨q,r,(cover_iff R).mpr (matches_of_true R a r)⟩

end Independent

end ReturnComparison.Gaussian
