import Gaussian.NativeTables

/-! Identical rational spectra give gln's full compact Frobenius
comparison, using only test injectivity and individual sphericity. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent.Native
open GeneralLinearForms.Unique GaussianFoundations Function NumberField LocalLanglandsTheory
open Parameters Filter
open GaussianFoundations.Motives (GalQ)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open scoped Classical
variable {D D' : LocalLanglandsTheory.Datum} {A B : Cpt}
  (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
  {p : Nat.Primes} {σ : GQ} {x : A} {y : B} {f : A → ℂ} {g : B → ℂ}

open GaussianFoundations.Theta (pnorm_ratPrimes ratPrimes pnorm_rat)


theorem test_at (h : CompleteTests D) (u : IsUnitaryRepCharacter f) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ s : Test baseQ, s.p = p → ∀ x, S.frobenius p x →
      f (compactPart S (s.value D).1) = f (x^s.m) := by
  obtain ⟨d,ρ,rfl⟩ := u
  have t : Injective placeQ := Subtype.val_injective.comp ratPrimes.injective
  obtain ⟨a,r⟩ := h.2 _ _ (from_compact_rep S ρ)
  filter_upwards [t.tendsto_cofinite.eventually r] with p k s j x b
  subst p
  exact (test_at S ρ k s (place_at s)).trans (power_at S ρ k b s.m).symm


theorem test_table (h : CompleteTests D) (l : CompleteTests D')
    (u : IsUnitaryRepCharacter f) (v : IsUnitaryRepCharacter g) :
    table S f = table T g → SameFrobeniusEigenvalues S.frobenius T.frobenius f g := by
  rw [table,table,Germ.coe_eq,EventuallyEq,tests_rational]
  intro j
  filter_upwards [test_at S h u,test_at T l v,j] with p a b k x y d e n
  obtain ⟨s,r,_,t⟩ := one_test D p
  have z := (a (s.power n) r x d).symm.trans
    ((k (s.power n) r).trans (b (s.power n) r y e))
  simpa only [Test.power,t,mul_one] using z

theorem test_gives (h : CompleteTests D) (l : CompleteTests D') (c : DensePlaces S)
    (b : tables S ⊆ tables T) : Gives S.frobenius T.frobenius := by
  refine ⟨⟨Eventually.of_forall (frobenius_nonempty S),c⟩,fun f a => ?_⟩
  obtain ⟨d,e,x⟩ := b ⟨f,a,rfl⟩
  exact ⟨d,e,test_table S T h l a e x.symm⟩

end WeilDescent.Native
end ReturnComparison.Gaussian
