import Gaussian.WeilHilbert
import GaussianModel.Foundations.Theta.Rational

/-! Every negative-degree-one local lift gives a test at the
same rational place. In particular a single test exists at each prime. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GeneralLinearForms.Unique GaussianFoundations Function NumberField LocalLanglandsTheory
open Parameters Filter
open GaussianFoundations.Motives (GalQ)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open scoped Classical
variable {D D' : LocalLanglandsTheory.Datum} {A B : Cpt}
  (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
  {p : Nat.Primes} {σ : GQ} {x : A} {y : B} {f : A → ℂ} {g : B → ℂ}

open GaussianFoundations.Theta (pnorm_ratPrimes ratPrimes pnorm_rat)
open Maass.Legs (mem_primesAbove exists_pnorm_eq_pow)
abbrev placeQ (p : Nat.Primes) := (ratPrimes p).val

theorem rat_below (P : Ideal (𝓞 Qb)) (mx : P.IsMaximal) (l : (p.val : 𝓞 Qb) ∈ P) :
    ∀ a : 𝓞 ℚ, a ∈ (placeQ p).asIdeal ↔ RingOfIntegers.mapRingHom baseQ a ∈ P := by
  obtain ⟨v,t⟩ := exists_below (p := p) baseQ mx l
  have b : (p.val : 𝓞 ℚ) ∈ v.asIdeal := (t _).mpr (by rw [map_natCast];exact l)
  obtain ⟨a,h,j,e⟩ := exists_pnorm_eq_pow (p := p) (𝔭 := v) b
  have k : a = 1 := le_antisymm (by simpa using j) h
  rw [k,pow_one] at e
  have q : v = placeQ p := by
    apply Rat.HeightOneSpectrum.primesEquiv.injective
    apply Subtype.ext
    rw [← pnorm_rat,← pnorm_rat]
    exact e.trans (pnorm_ratPrimes p).symm
  exact q ▸ t

theorem frob_weil (h : Deg (D.P p) p σ (-1)) :
    D.Weil baseQ (placeQ p) p 1 σ (-1) := by
  have m : D.prime p 1 = D.P p := by
    ext z
    change D.gal 1 • z ∈ D.P p ↔ _
    rw [map_one,one_smul]
  rw [LocalLanglandsTheory.Datum.Weil,m]
  refine ⟨rat_below _ (D.max p).1 (D.max p).2,fun a => σ.commutes a,?_⟩
  rw [show (placeQ p).asIdeal.absNorm = p.val from pnorm_ratPrimes p]
  exact h

theorem one_test (D : LocalLanglandsTheory.Datum) (p : Nat.Primes) :
    ∃ s : Test baseQ, s.p = p ∧ s.v = placeQ p ∧ s.m = 1 := by
  have := (D.max p).1
  obtain ⟨u,h⟩ := Motives.Arithmetic.exists_frobenius_at p.property (D.max p).2
  refine ⟨⟨placeQ p,p,_,(D.max p).1,(D.max p).2,
    rat_below _ (D.max p).1 (D.max p).2,u⁻¹,fun a => (u⁻¹).commutes a,1,
    ⟨0,1,by simp,?_⟩,1⟩,rfl,rfl,rfl⟩
  intro z
  have k := (D.P p).neg_mem (h (u⁻¹ • z))
  simpa [show (placeQ p).asIdeal.absNorm = p.val from pnorm_ratPrimes p] using k

end WeilDescent

end ReturnComparison.Gaussian
