import Gaussian.NativeFlat

noncomputable section
namespace ReturnComparison.Gaussian
namespace Reduction
open WeilDescent WeilDescent.Native
open GeneralLinearForms.Unique (CentralIsogenyKernel Adapted)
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


abbrev reduced (u : Shape.Shape L) (h : W.IsWeil) (m : W.IsQuotient L φ) [(flat s).Normal] :=
  reduce (splitClock s) (flat s) (invisible s u h m)

abbrev reducedWeil (u : Shape.Shape L) (h : W.IsWeil) (m : W.IsQuotient L φ) [(flat s).Normal] :=
  factor (splitClock s) (flat s) (invisible s u h m) φ (kills s u h m)

abbrev reducedClock (u : Shape.Shape L) (h : W.IsWeil) (m : W.IsQuotient L φ) [(flat s).Normal] :=
  clock (splitClock s) (flat s) (invisible s u h m)

theorem over_weil (a : Foundations ℚ) (r : FiniteLaws L ℚ) (q : FiniteLaws M ℚ)
    (u : Shape.Shape L) (v : Shape.Shape M)
    (h : W.IsWeil) (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ) :
    ∃ (_ : (flat s).Normal) (_ : (flat t).Normal) (w : Native.factor s ⧸ flat s ≃ₜ* Native.factor t ⧸ flat t),
      TestComparison (reduced s u h m).datum (reduced t v h n).datum
        ((reducedClock s u h m).lift (reducedClock t v h n) w) ∧
      ∀ z, reducedWeil t v h n ((reducedClock s u h m).lift (reducedClock t v h n) w z) =
        reducedWeil s u h m z := by
  obtain ⟨i,j,w,k,_⟩ := (isogenous s t a r q u v h m n).2
  let S := reducedClock s u h m
  let T := reducedClock t v h n
  have C := comparison (splitClock s) (flat s) (invisible s u h m)
    (splitClock t) (flat t) (invisible t v h n) k (native_complete a r) (native_complete a q)
  have x := original_link L m
  have y := original_link M n
  have d := factor_gal (splitClock s) (flat s) (invisible s u h m) φ (kills s u h m) x.gal
  have f := factor_gal (splitClock t) (flat t) (invisible t v h n) ψ (kills t v h n) y.gal
  obtain ⟨g,_,b,z⟩ := test_correct
    (D := (reduced s u h m).datum) (D' := (reduced t v h n).datum)
    (φ := reducedWeil s u h m) (φ' := reducedWeil t v h n)
    h (factor_onto _ _ _ _ _ n.onto) d f C
    (Eventually.of_forall fun j => uniform_rank h y
      (D := (reduced s u h m).datum) (D' := (reduced t v h n).datum) d f
      (factor_support _ _ _ _ _ (linked_lifts h x (towerAt j)))
      (factor_support _ _ _ _ _ (linked_lifts h y (towerAt j)))).frequently
  have l : adjust (S.lift T w) g = S.lift T (adjust w (S.f g).2) := by
    ext u
    rw [adjust_apply,lift_adjust]
  rw [l] at b z
  exact ⟨i,j,_,b,z⟩

end Reduction
end ReturnComparison.Gaussian
