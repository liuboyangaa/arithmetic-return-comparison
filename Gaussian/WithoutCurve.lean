import Gaussian.SaturateRational

/-! Obtain the periods and operator selection from a further
realization of the matrix model. No HasCurve hypothesis on P. -/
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
    {R : Realisation N Ω} {P : Lin} [World P] [Sheaves P] [Places P]
    {f : Ext Ω P} {K : Cover (Θ.map (f.comp R.ext).weak) Y} {q : Y →ₜ* Z}


open GaussianFoundations.Large (Same)
variable {A : Zones Ω}


theorem aligned_family [G : Arith P] (f : Ext Ω P)
    (s : Spread Θ Θ.primes) (h : Conductors.Matches γ R.curve)
    (d : (Θ.map (f.comp R.ext).weak).A = G.Θ.A) :
    ∃ a : GalQ, ∀ A : Zones Ω, Fits G.W (zonesMap A f) → ∀ p,
      A.primes.ord p =ᵐ[volume] R.curve.ord p ∧ Stable (Scalars.twisted γ a) R.curve A p := by
  have w := exceptional_primes (G := G) f s d
  obtain ⟨T,_,_,S,_,k⟩ := exists_curve G.Θ
  let H := Arith.map S.ext
  have b : (Θ.map ((S.ext.comp f).comp R.ext).weak).A = H.Θ.A := by
    change (fun t => S.ext ((Θ.map (f.comp R.ext).weak).A t)) = _
    rw [d]
    rfl
  obtain ⟨r,M,m,u⟩ := arithmetic_probes H rfl k
  obtain ⟨a,j⟩ := readout_from_extension (S.ext.comp f) (family_same b)
    (fun p => (Same.div_iff S.ext).mpr (w p)) r s h m
  refine ⟨a,fun A l p => ?_⟩
  have y := recover_orders s h f G l p (w p)
  have v : Fits H.W (zonesMap A (S.ext.comp f)) := l.map S.ext
  refine ⟨y,j A p y ?_ (u _ v p)⟩
  rw [H.primes_eq,v.primes]
  exact Same.refl _

end Independent
end ReturnComparison.Gaussian
