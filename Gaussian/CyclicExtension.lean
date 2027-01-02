import Gaussian.CyclicCoordinates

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


open GeneralLinearForms.Unique (componentMapKernel pre Alike)
open GaussianFoundations.Motives (GalQ)
open OpenGroups CyclicLift
abbrev Families (L M : Langlands) (R : L.Z → M.Z → Prop) : Prop :=
  Family (Γ := { G := GalQ }) L.gal M.gal R

theorem take_time {R : Native.factor s → Native.factor t → Prop} {p : L.Z → M.Z → Prop}
    (a : Family (Γ := { G := GalQ }) (splitClock s).γ (splitClock t).γ R)
    (u : ∀ x y, (s.f x).1 = (t.f y).1 → R (s.f x).2 (t.f y).2 → p x y) :
    Families L M p := by
  obtain ⟨b,k⟩ := a
  refine ⟨extend s t ⊥ b,fun σ => ?_⟩
  obtain ⟨w,l,j⟩ := k σ
  let U := cyclic (Γ := { G := GalQ }) σ
  refine ⟨extend s t U w,fun x => ?_,fun x z r => ?_⟩
  · let y := extend s t U w x
    have e := extended s t w x
    have d := l (coordinates s U x).2
    constructor
    · refine ((splitClock s).gal x.val).symm.trans (d.1.trans ?_)
      exact (congrArg (splitClock t).γ (congrArg Prod.snd e).symm).trans
        ((splitClock t).gal y.val)
    · apply u _ _ (congrArg Prod.fst e).symm
      rw [e]
      exact d.2
  · apply t.f.injective
    refine (extended s t w x).trans (Eq.trans ?_ (extended s t (U := ⊥) b z).symm)
    exact Prod.ext (congrArg (fun y => (s.f y).1) r)
      (j (coordinates s U x).2 (coordinates s ⊥ z).2 (congrArg (fun y => (s.f y).2) r))

end Reduction
end ReturnComparison.Gaussian
