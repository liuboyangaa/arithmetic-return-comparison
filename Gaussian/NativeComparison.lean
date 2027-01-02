import Gaussian.NativeExact

/-! Comparison of two native models over an arbitrary fixed Weil
quotient. No use of the other gln interface's Datum.Laws. -/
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

def AllNative (L M : Langlands) (e : L.Z ≃ₜ* M.Z) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E], Unramified E → FiniteLaws L E → FiniteLaws M E →
    ∀ (i : E →+* Qb) (P : Isobaric E) (x : L.Z), M.χ i P (e x) = L.χ i P x

theorem compare_models (a : Foundations ℚ) (r : IsModel ℚ L) (q : IsModel ℚ M)
    (h : W.IsWeil) (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ)
    (c : St_weil) (j : TateLifts M.Z) :
    ∃ e : L.Z ≃ₜ* M.Z, (∀ z, ψ (e z) = φ z) ∧ (∀ z, M.gal (e z) = L.gal z) ∧
      (∀ z, (t.f (e z)).1 = (s.f z).1) ∧
      (∀ P : Isobaric ℚ, ∀ z, M.χ baseQ P (e z) = L.χ baseQ P z) ∧ AllNative L M e := by
  obtain ⟨w,_,C,b⟩ := native_exact s t a (of_model r) (of_model q) r.shape q.shape h m n c
    (tate_separates t j)
  refine ⟨(splitClock s).lift (splitClock t) w,b,C.lies,fun z => ?_,?_,?_⟩
  · exact congrArg Prod.fst ((splitClock s).lifted (splitClock t) w z)
  · exact native_labels C (unramified a) (of_model r) (of_model q) baseQ
  · exact fun _ _ _ f k l => native_labels C f k l

theorem compare_all_fields (a : ∀ E [Field E] [NumberField E], Foundations E)
    (r : Shape.Shape L) (q : Shape.Shape M)
    (b : ∀ E [Field E] [NumberField E], L.Laws E)
    (d : ∀ E [Field E] [NumberField E], M.Laws E)
    (h : W.IsWeil) (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ)
    (c : St_weil) (j : TateLifts M.Z) :
    ∃ e : L.Z ≃ₜ* M.Z, (∀ z, ψ (e z) = φ z) ∧ (∀ z, M.gal (e z) = L.gal z) ∧
      ∀ (E : Type) [Field E] [NumberField E] (i : E →+* Qb) (P : Isobaric E) (x : L.Z),
        M.χ i P (e x) = L.χ i P x := by
  obtain ⟨s⟩ := r.split
  obtain ⟨t⟩ := q.split
  obtain ⟨w,_,C,p⟩ := native_exact s t (a ℚ) (of_laws (b ℚ)) (of_laws (d ℚ)) r q h m n c
    (tate_separates t j)
  exact ⟨_,p,C.lies,fun E _ _ => native_labels C (unramified (a E)) (of_laws (b E)) (of_laws (d E))⟩

end WeilDescent.Native
end ReturnComparison.Gaussian
