import Gaussian.SharpDescent

/-! Only cofinite rational agreement with the base is required for
the independent matrix system. C is a marking of that system alone. -/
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

def RationalFit (R : Realisation N Ω) (f : Ext Ω P) (C : Zones P) : Prop :=
  ∀ p, Same (C.primes.div p) (f.div ((R.ext.weak.primes Θ.primes).div p))

theorem aligned_balance [G : Arith P] (f : Ext Ω P)
    (s : Spread Θ Θ.primes) (h : Conductors.Matches γ R.curve)
    (d : (Θ.map (f.comp R.ext).weak).A = G.Θ.A) (z : Fits G.W C) :
    RationalFit R f C ∧ ∃ a : GalQ, Balance R (Scalars.twisted γ a) f C := by
  obtain ⟨T,_,_,S,_,k⟩ := exists_curve G.Θ
  let H := Arith.map S.ext
  have b : (Θ.map ((S.ext.comp f).comp R.ext).weak).A = H.Θ.A := by
    change (fun t => S.ext ((Θ.map (f.comp R.ext).weak).A t)) = _
    rw [d]
    rfl
  have w := exceptional_primes (G := H) (S.ext.comp f) s b
  obtain ⟨r,M,m,u⟩ := arithmetic_probes H rfl k
  have q : Fits H.W (zonesMap C S.ext) := z.map S.ext
  have e (p) : Same (H.Θ.primes.div p) ((zonesMap C S.ext).primes.div p) := by
    rw [H.primes_eq,q.primes]
    exact Same.refl _
  obtain ⟨a,j⟩ := joint_equality (S.ext.comp f) (family_same b) w r s h m e (u _ q)
  refine ⟨fun p => (Same.div_iff S.ext).mp ((e p).symm.trans (w p)),a,?_⟩
  intro p B c D V t l e
  rw [j p B c D V t l e]
  exact congrArg ENNReal.ofReal (shortfall_map S.ext (f.div V) (C.div (oneOn p B)))

theorem arithmetic_balance (s : Spread Θ Θ.primes) (h : Conductors.Matches γ R.curve)
    (f : Ext Ω P) (G : Arith P) (d : Coarse R f G.Θ.primes) (z : Fits G.W C) :
    RationalFit R f C ∧ ∃ a : GalQ, Balance R (Scalars.twisted γ a) f C :=
  aligned_balance (G := replace_theta G d) f s h rfl z

end Independent
end ReturnComparison.Gaussian
