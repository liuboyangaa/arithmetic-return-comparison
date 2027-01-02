import Gaussian.JointDiagrams
import Gaussian.NativeDiagrams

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

open JointDiagrams
variable {F : L.Z → M.Z}

open Set

theorem compact_all (a : Foundations ℚ) (r : FiniteLaws L ℚ) (q : FiniteLaws M ℚ)
    (u : Shape.Shape L) (v : Shape.Shape M)
    (h : W.IsWeil) (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ) :
    IsCompact {g : L.Z → M.Z | ∃ e, Compatible s t φ ψ e ∧ g = ⇑e} := by
  let C := {g : L.Z → M.Z | Exact (L.χ baseQ) (M.χ baseQ) g}
  have d : IsClosed C := by
    simp only [C,MixedMoments.Exact,ofPred_forall]
    refine isClosed_iInter fun P => isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_iInter fun z => isClosed_eq continuous_const ?_
    exact (label_continuous q P).comp (by fun_prop)
  convert (compact_section (π := ⇑φ) (ρ := ⇑ψ) (compact_fibres t n)).inter_right d using 1
  ext g
  exact (detects_map s t a r q u v h m n).symm

theorem closed_family {ι : Type*} (C : ι → Set (L.Z → M.Z)) (d : ∀ i, IsClosed (C i))
    (a : Foundations ℚ) (r : FiniteLaws L ℚ) (q : FiniteLaws M ℚ)
    (u : Shape.Shape L) (v : Shape.Shape M)
    (h : W.IsWeil) (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ) :
    (∃ e, Compatible s t φ ψ e ∧ ∀ i, ⇑e ∈ C i) ↔
      ∀ z : Finset ι, ∃ e, Compatible s t φ ψ e ∧ ∀ i ∈ z, ⇑e ∈ C i := by
  constructor
  · rintro ⟨e,b,k⟩ z
    exact ⟨e,b,fun i _ => k i⟩
  intro p
  have w (z : Finset ι) :
      ({g : L.Z → M.Z | ∃ e, Compatible s t φ ψ e ∧ g = ⇑e} ∩ ⋂ i ∈ z, C i).Nonempty := by
    obtain ⟨e,b,k⟩ := p z
    exact ⟨_,⟨e,b,rfl⟩,mem_iInter.mpr fun i => mem_iInter.mpr (k i)⟩
  obtain ⟨_,⟨e,b,rfl⟩,k⟩ :=
    (compact_all s t a r q u v h m n).inter_iInter_nonempty C d w
  exact ⟨e,b,mem_iInter.mp k⟩

end WeilDescent.Native
end ReturnComparison.Gaussian
