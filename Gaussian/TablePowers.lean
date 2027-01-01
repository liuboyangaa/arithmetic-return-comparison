import Gaussian.CompactTables

/-! Equivalence between one cofinite trace table and uniform
cofinite Frobenius power traces, without any continuity of a
comparison map or any choice of maps between the two groups. -/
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

theorem place_at (s : Test baseQ) : s.v = placeQ s.p := by
  apply Rat.HeightOneSpectrum.primesEquiv.injective
  apply Subtype.ext
  rw [← pnorm_rat,← pnorm_rat]
  exact (rational_norm s).trans (pnorm_ratPrimes _).symm

theorem at_table (h : Correspondence D baseQ) (u : IsUnitaryRepCharacter f) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ s : Test baseQ, s.p = p → ∀ x, S.frobenius p x →
      f (compactPart S (s.value D).1) = f (x^s.m) := by
  obtain ⟨d,ρ,rfl⟩ := u
  have t : Injective placeQ := Subtype.val_injective.comp ratPrimes.injective
  obtain ⟨a,_,r⟩ := h.forms _ _ (from_compact_rep S ρ)
  filter_upwards [t.tendsto_cofinite.eventually r] with p k s j x b
  subst p
  exact (test_at S ρ k s (place_at s)).trans (power_at S ρ k b s.m).symm

theorem frobenius_nonempty (p : Nat.Primes) : ∃ x, S.frobenius p x := by
  obtain ⟨s,rfl,_,u⟩ := one_test D p
  exact ⟨_,(S.first s u).2⟩

theorem table_iff (h : Correspondence D baseQ) (l : Correspondence D' baseQ)
    (u : IsUnitaryRepCharacter f) (v : IsUnitaryRepCharacter g) :
    table S f = table T g ↔ SameFrobeniusEigenvalues S.frobenius T.frobenius f g := by
  rw [table,table,Germ.coe_eq,EventuallyEq,tests_rational]
  constructor
  · intro j
    filter_upwards [at_table S h u,at_table T l v,j] with p a b k x y d e n
    obtain ⟨s,r,_,t⟩ := one_test D p
    have z := (a (s.power n) r x d).symm.trans
      ((k (s.power n) r).trans (b (s.power n) r y e))
    simpa only [Test.power,t,mul_one] using z
  · intro j
    filter_upwards [at_table S h u,at_table T l v,j] with p a b k s r
    obtain ⟨x,d⟩ := frobenius_nonempty S p
    obtain ⟨y,e⟩ := frobenius_nonempty T p
    exact (a s r x d).trans ((k x y d e s.m).trans (b s r y e).symm)

end WeilDescent

end ReturnComparison.Gaussian
