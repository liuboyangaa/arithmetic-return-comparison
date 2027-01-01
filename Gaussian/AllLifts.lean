import Gaussian.ParameterRank

/-! The semantics of a match at every lift, independently of the
choice made to define the recording map. -/
noncomputable section
namespace ReturnComparison.Gaussian
open NumberField Filter Matrix RamanujanSelberg LocalLanglandsTheory
open GaussianFoundations.Motives.Arithmetic (exists_smul_prime liesOver)
open scoped Pointwise Topology ComplexConjugate
open Spectrum
namespace Parameters

variable {D D' : Datum} {K : Type} [Field K] [NumberField K] {ε : K →+* Qb}
  {v : Pl K} {p : Nat.Primes} {x : D.Z} {σ : GQ} {i : ℤ} {c : SU2}
  {n m : ℕ}

open Maass.Legs (primesAbove mem_primesAbove eventually_primesAbove exists_pnorm_eq_pow)
variable {χ : positive (fieldGroup D ε)} {ψ : positive (fieldGroup D' ε)}

theorem Test.at_lift (s : Test ε) (e : D.prime s.p x = s.P) :
    D.Weil ε s.v s.p x s.σ (-s.m) := by
  rw [Datum.Weil,e]
  exact ⟨s.below,s.fixes,s.degree⟩

def Test.lift (s : Test ε) (x : D.Z) (e : D.prime s.p x = s.P) : fieldGroup D ε :=
  ⟨_,loc_in_field (s.at_lift e) s.c⟩

theorem Test.prime_choice (s : Test ε) (D : Datum) : D.prime s.p (s.choice D) = s.P :=
  (prime_hit D s.p s.P s.mx s.lies).choose_spec

theorem any_lift (h : Correspondence D ε) (χ : positive (fieldGroup D ε)) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ s : Test ε, s.p = p →
      ∀ x : D.Z, ∀ e : D.prime s.p x = s.P,
        χ.val (s.lift x e) = χ.val (s.value D) := by
  obtain ⟨_,ρ,r,rfl⟩ := matrix_form χ
  obtain ⟨a,_,l⟩ := h.forms _ _ r
  filter_upwards [eventually_primesAbove.mpr l] with p k s t x e
  have j := k _ (show s.v ∈ primesAbove K p by rw [← t]; exact s.above)
  exact (j _ _ _ _ _ (s.at_lift e)).trans (j _ _ _ _ _ (s.weil D)).symm

theorem all_lifts (h : Correspondence D ε) (k : Correspondence D' ε) :
    recording D ε χ = recording D' ε ψ ↔
    ∀ᶠ p : Nat.Primes in cofinite, ∀ s : Test ε, s.p = p →
      ∀ x : D.Z, ∀ y : D'.Z, ∀ e : D.prime s.p x = s.P, ∀ f : D'.prime s.p y = s.P,
        χ.val (s.lift x e) = ψ.val (s.lift y f) := by
  constructor
  · intro eq
    filter_upwards [any_lift h χ,any_lift k ψ,recordings_eq.mp eq] with p u v r s a x y e f
    exact (u _ a x e).trans ((r _ a).trans (v _ a y f).symm)
  · intro eq
    apply recordings_eq.mpr
    exact eq.mono fun _ r s a =>
      r _ a _ _ (s.prime_choice D) (s.prime_choice D')

end Parameters

end ReturnComparison.Gaussian
