import Gaussian.ReducedLabels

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
    {L M : Langlands} {A B : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B] {v : Pl K} {p : Nat.Primes} {n d m : ℕ}
    {P : Isobaric K} {x : L.Z} {σ : GQ}


open GeneralLinearForms.Unique (St_weil)
open GeneralLinearForms.MainStatements₂.LanglandsGroupUniqueness (TateLifts IsModel)
variable (s : Shape.Splitting L) (t : Shape.Splitting M)
    {φ : L.Z →ₜ* W.W} {ψ : M.Z →ₜ* W.W}


variable (f : Map (original L).datum A) (g : Map (original M).datum B)
  {w : f.datum.Z ≃ₜ* g.datum.Z}

include s t in
theorem agreement_iff (p : IsOpenMap f.π) (q : IsOpenMap g.π)
    (a : Foundations ℚ) (r : FiniteLaws L ℚ) (d : FiniteLaws M ℚ)
    (C : TestComparison f.datum g.datum w)
    (b : Unramified K) (h : FiniteLaws L K) (k : FiniteLaws M K) :
    Agreement f g w i P ↔ Silent f i P ∨ Silent g i P := by
  refine ⟨fun e => Or.inl (forced f g e).1,?_⟩
  rintro (z|z)
  · have l' : ∀ x, f.datum.gal (w.symm x) = g.datum.gal x := by
      intro x
      rw [← C.lies,w.apply_symm_apply]
    have e := on_right g f q p (splitClock t).open_map
      (native_complete a d) l' (Map.back C.reads) b k h z
    exact fun x y l => (e y x (w.symm_apply_eq.mpr l.symm)).symm
  · exact on_right f g p q (splitClock s).open_map (native_complete a r)
      C.lies C.reads b h k z

end Reduction
end ReturnComparison.Gaussian
