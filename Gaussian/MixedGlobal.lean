import Gaussian.MixedFrobenius

noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent.Native
open GaussianFoundations GaussianFoundations.Ideles
open QuaternionForms QuaternionForms.Weil QuaternionForms.Weil.Numbers
open GeneralLinearForms.MainStatements₂
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open GeneralLinearForms.Unique (Cpt Der Hilbert)
open RamanujanSelberg (Pl q)
open LocalLanglandsTheory NumberField Filter Function
open Parameters Realization Spectrum
open scoped Classical Pointwise ComplexConjugate
variable {W : Candidate} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
    {L M : Langlands} {A B : Cpt} {v : Pl K} {p : Nat.Primes} {n d m : ℕ}
    {P : Isobaric K} {x : L.Z} {σ : GQ}


open GeneralLinearForms.Unique (St_weil)
open GeneralLinearForms.MainStatements₂.LanglandsGroupUniqueness (TateLifts IsModel)
variable (s : Shape.Splitting L) (t : Shape.Splitting M)
    {φ : L.Z →ₜ* W.W} {ψ : M.Z →ₜ* W.W}

open MixedMoments
open GeneralLinearForms.Unique (IsUnitaryRepCharacter Alike)


theorem mixed_global (a : Foundations ℚ) (r : FiniteLaws L ℚ) (q : FiniteLaws M ℚ)
    (u : Shape.Shape L) (v : Shape.Shape M)
    (h : W.IsWeil) (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ)
    (k : MixedFrobenius s t) : ∃ e, Compatible s t φ ψ e := by
  let S := splitClock s
  let T := splitClock t
  obtain ⟨w,p⟩ := mixed_compact s t a r q u v h m n k
  have C : TestComparison (original L).datum (original M).datum (S.lift T w) :=
    ⟨S.over_gal T p.1,S.open_map,native_complete a r,
      test_rational S T (native_complete a r) (native_complete a q) p.2⟩
  have x := original_link L m
  have y := original_link M n
  obtain ⟨g,_,d,f⟩ := test_correct (D := (original L).datum) (D' := (original M).datum)
    h n.onto x.gal y.gal C (Eventually.of_forall fun k => uniform_rank h y
      (D := (original L).datum) (D' := (original M).datum) x.gal y.gal
      (linked_lifts h x (towerAt k)) (linked_lifts h y (towerAt k))).frequently
  have z : adjust (S.lift T w) g = S.lift T (adjust w (S.f g).2) := by
    ext z
    rw [adjust_apply,lift_adjust]
  rw [z] at d f

  refine ⟨_,f,d.lies,fun z => ?_,native_labels d (unramified a) r q baseQ,
    fun _ _ _ l a b => native_labels d l a b⟩
  exact congrArg Prod.fst (S.lifted T (adjust w (S.f g).2) z)

end WeilDescent.Native
end ReturnComparison.Gaussian
