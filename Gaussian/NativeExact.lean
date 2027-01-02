import Gaussian.NativeTate

/-! Starting with two native rational models. No compatible tables,
comparison maps, density or Galois component identifications as inputs. -/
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

theorem native_preserves (a : Foundations ℚ) (r : FiniteLaws L ℚ) (q : FiniteLaws M ℚ)
    (u : Shape.Shape L) (v : Shape.Shape M)
    (h : W.IsWeil) (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ)
    (c : St_weil) (j : CentralKernel.Separated (Der (factor t))) :
    ∃ w : factor s ≃ₜ* factor t, CentralKernel.Preserves
      (splitClock s).frobenius (splitClock t).frobenius (splitClock s).γ (splitClock t).γ w := by
  have b := shape_over (splitClock s) u
  have d := shape_over (splitClock t) v
  have k := native_tables (splitClock s) (splitClock t) a r q
    (quotient_characters L (splitClock s) h m) (quotient_characters M (splitClock t) h n)
  have f := test_isogeny (splitClock s) (splitClock t) (native_complete a r) (native_complete a q)
    b d (shape_dense s) (shape_dense t) k (original_types L (splitClock s) c h b m)
    (original_hilbert L (splitClock s) h b m)
  obtain ⟨w,p,_⟩ := CentralKernel.lift f j
  exact ⟨w,p⟩

theorem native_exact (a : Foundations ℚ) (r : FiniteLaws L ℚ) (q : FiniteLaws M ℚ)
    (u : Shape.Shape L) (v : Shape.Shape M)
    (h : W.IsWeil) (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ)
    (c : St_weil) (j : CentralKernel.Separated (Der (factor t))) :
    ∃ w : factor s ≃ₜ* factor t, CentralKernel.Preserves
      (splitClock s).frobenius (splitClock t).frobenius (splitClock s).γ (splitClock t).γ w ∧
      TestComparison (original L).datum (original M).datum ((splitClock s).lift (splitClock t) w) ∧
      ∀ z, ψ ((splitClock s).lift (splitClock t) w z) = φ z := by
  let S := splitClock s
  let T := splitClock t
  obtain ⟨w,p⟩ := native_preserves s t a r q u v h m n c j
  have C : TestComparison (original L).datum (original M).datum (S.lift T w) :=
    ⟨S.over_gal T p.1,S.open_map,native_complete a r,
      test_rational S T (native_complete a r) (native_complete a q) p.2⟩
  have x := original_link L m
  have y := original_link M n
  obtain ⟨g,b,d,f⟩ := test_correct (D := (original L).datum) (D' := (original M).datum)
    h n.onto x.gal y.gal C (Eventually.of_forall fun k => uniform_rank h y
      (D := (original L).datum) (D' := (original M).datum) x.gal y.gal
      (linked_lifts h x (towerAt k)) (linked_lifts h y (towerAt k))).frequently
  have z : adjust (S.lift T w) g = S.lift T (adjust w (S.f g).2) := by
    ext z
    rw [adjust_apply,lift_adjust]
  rw [z] at d f
  exact ⟨_,preserves_adjust p ((S.gal g).trans b),d,f⟩

end WeilDescent.Native
end ReturnComparison.Gaussian
