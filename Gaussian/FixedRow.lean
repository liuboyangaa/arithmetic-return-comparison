import Gaussian.ReturnOnTop
import Gaussian.ScalarProjection

/-! For a covered row the independent mark need only be fixed by
one nontrivial Galois element coming from a period. -/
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

open ShtukaTheory
variable [Sheaves Ω] [Places Ω] {c : GaussianFoundations.Curve Ω Z} {A : Zones Ω}

theorem fixed_row (h : Conductors.Matches γ c) (p : Nat.Primes)
    (e : A.primes.ord p =ᵐ[volume] c.ord p) :
    Stable γ c A p ↔ ∀ᵐ v ∂curveLaw c p, ∃ z ∈ c.stab v,
      γ z ≠ 1 ∧ γ z • mark A p v = mark A p v := by
  rw [zone_criterion h A p e]
  constructor
  · intro a
    filter_upwards [a] with v m
    obtain ⟨z,j,k⟩ := row_tag m
    exact ⟨z,j,k,carries_fixed (show Carries γ (c.stab v) p _ from m) j⟩
  · intro a
    filter_upwards [a,gaussian_return h p] with v ⟨z,j,k,q⟩ ⟨u,m,_⟩
    exact fixed_unique k (carries_fixed (show Carries γ (c.stab v) p u from m) j) q ▸ m

theorem first_exists (h : Conductors.Matches γ c) (p : Nat.Primes)
    (e : A.primes.ord p =ᵐ[volume] c.ord p)
    (s : ∀ᵐ v ∂curveLaw c p, ∃ z ∈ c.stab v, (mark A p v).IsFrob (γ z)) :
    Stable γ c A p := by
  apply (fixed_row h p e).mpr
  filter_upwards [s] with v ⟨z,j,k⟩
  have hp : (mark A p v).p.Prime := by rw [mark_prime]; exact p.property
  exact ⟨z,j,positive_ne_one hp one_pos (by simpa using (local_first hp).mpr k :
    γ z ∈ slice (localGroup (mark A p v) hp) ((1 : ℕ) : ℤ)),k.smul_eq⟩

end Independent

end ReturnComparison.Gaussian
