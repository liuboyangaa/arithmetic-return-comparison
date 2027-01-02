import Gaussian.TraceInclusion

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


def TraceGap (L M : Langlands) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (x : I → L.Z) (d : Finset (Isobaric ℚ)) (ε : ℝ),
    0 < ε ∧ ∀ y : I → M.Z, ∃ P ∈ d, ∃ i j k,
      ε ≤ dist (L.χ baseQ P (x i * x j * (x k)⁻¹))
        (M.χ baseQ P (y i * y j * (y k)⁻¹))

theorem trace_failure : TraceGap L M ↔ ¬ TraceInclusion L M := by
  unfold TraceGap TraceInclusion Inclusion
  push Not
  rfl

theorem obstruction_iff (a : Foundations ℚ) (r : FiniteLaws L ℚ) (q : FiniteLaws M ℚ)
    (u : Shape.Shape L) (v : Shape.Shape M)
    (h : W.IsWeil) (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ) :
    TraceGap L M ↔ ¬ ∃ e, Compatible s t φ ψ e := by
  rw [trace_failure,trace_iff s t a r q u v h m n]

include s t in
theorem gap_symmetry (a : Foundations ℚ) (r : FiniteLaws L ℚ) (q : FiniteLaws M ℚ)
    (u : Shape.Shape L) (v : Shape.Shape M)
    (h : W.IsWeil) (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ) :
    TraceGap L M ↔ TraceGap M L := by
  rw [trace_failure,trace_failure]
  apply not_congr
  constructor
  · intro b
    obtain ⟨e,k⟩ := (trace_iff s t a r q u v h m n).mp b
    exact inclusion_of_hom (w := e.symm.toMonoidHom) fun P z => by
      change _ = L.χ baseQ P (e.symm z)
      rw [← k.rational,e.apply_symm_apply]
  · intro b
    obtain ⟨e,k⟩ := (trace_iff t s a q r v u h n m).mp b
    exact inclusion_of_hom (w := e.symm.toMonoidHom) fun P z => by
      change _ = M.χ baseQ P (e.symm z)
      rw [← k.rational,e.apply_symm_apply]

end WeilDescent.Native
end ReturnComparison.Gaussian
