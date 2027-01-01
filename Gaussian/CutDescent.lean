import Gaussian.CompactDescent

/-! The compact test descends on each individual prime cut, including
cuts of zero mass. It does not require a measurable choice of a lift. -/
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

open Set GaussianFoundations.Lin.Sub
variable [Sheaves Ω] [Places Ω] {P : Lin} [World P] [Sheaves P] [Places P]
    {A : Zones Ω} {p : Nat.Primes} {B : Set ShtukaTheory.AlgebraicPrime}

theorem cut_descent (f : Ext Ω P) {S : Set Z} (s : IsCompact S)
    (l : ShtukaTheory.AlgebraicPrime.LocConst (· ∈ B))
    (a : ∀ᵐ v, 0 < cut (zonesMap A f) p B v → ∃ z ∈ S, fixes (f.comp φ) N v z) :
    ∀ᵐ v, 0 < cut A p B v → ∃ z ∈ S, fixes φ N v z := by
  let V := A.div (oneOn p B)
  have b : 0 ≤ V := A.div_nonneg (simple_oneOn p l) (oneOn_nonneg _ _)
  have m : V ≤ A.primes.div p := A.div_mono (simple_oneOn p l)
    (simple_over _) (oneOn_le _ _)
  by_cases k : 0 < ddeg V
  · obtain ⟨D,u,h,e⟩ := AbelianMotives.BaseExistence₄.Transfer.exists_primes A.primes b k m
    have r : (f.weak.primes D).div p = u • f.div V := by
      rw [WeakExt.primes_div,Ext.weak_div,e,map_smul]
    apply (AbelianMotives.BaseExistence₄.Transfer.ae_iff h b e).mp
    apply compact_descent D p f s
    exact (AbelianMotives.BaseExistence₄.Transfer.ae_iff h (f.div_nonneg b) r).mpr a
  · have h := integral_eq_zero_iff_of_nonneg (order_nonneg V) (integrable_order V)
    have e := h.mp ((integral_order b).trans
      ((not_lt.mp k).antisymm (divisor_degree_nonneg b)))
    filter_upwards [e] with v x n
    exact (n.ne' x).elim

end Independent

end ReturnComparison.Gaussian
