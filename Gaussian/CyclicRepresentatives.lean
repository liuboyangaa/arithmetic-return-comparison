import Gaussian.CyclicExtension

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
variable [(defect φ).Normal] [(defect ψ).Normal]

def PairedTests (s : Shape.Splitting L) (t : Shape.Splitting M)
    (φ : L.Z →ₜ* W.W) (ψ : M.Z →ₜ* W.W)
    [(defect φ).Normal] [(defect ψ).Normal]
    (e : L.Z ⧸ defect φ ≃ₜ* M.Z ⧸ defect ψ) (R : Native.factor s → Native.factor t → Prop)
    (x : L.Z) (y : M.Z) : Prop :=
  ψ y = φ x ∧ Paired φ ψ e x y ∧ (s.f x).1 = (t.f y).1 ∧
    R (s.f x).2 (t.f y).2

theorem first_family (a : Foundations ℚ) (r : FiniteLaws L ℚ) (q : FiniteLaws M ℚ)
    (u : Shape.Shape L) (v : Shape.Shape M)
    (h : W.IsWeil) (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ) :
    ∃ e, Full φ ψ e ∧ ∃ R : Native.factor s → Native.factor t → Prop,
      GeneralLinearForms.Unique.Strong (splitClock s).γ (splitClock t).γ R ∧
      (∀ x y, R x y → GeneralLinearForms.Unique.Rel (splitClock s).frobenius (splitClock t).frobenius x y) ∧
      Families L M (PairedTests s t φ ψ e R) := by
  have i := flat_normal s
  have k := flat_normal t
  obtain ⟨w,⟨R,rs,rl,y⟩,c,b⟩ := cyclic_weil s t a r q u v h m n
  let S := reducedClock s u h m
  let T := reducedClock t v h n
  let F := reduced s u h m
  let G := reduced t v h n
  obtain ⟨ι,l⟩ := present s u h m
  obtain ⟨κ,z⟩ := present t v h n
  let α := S.lift T w
  let e := ι.trans (α.trans κ.symm)
  have tag (x y) : Paired φ ψ e x y ↔ α (F.π x) = G.π y := by
    change κ.symm (α (ι (projectDefect φ x))) = projectDefect ψ y ↔ _
    rw [l,κ.symm_apply_eq,z]
  have p (x y) (g : Paired φ ψ e x y) : ψ y = φ x := by
    have e := (tag _ _).mp g
    exact (factor_value (splitClock t) (flat t) (invisible t v h n) ψ (kills t v h n) y).symm.trans
      ((congrArg (reducedWeil t v h n) e.symm).trans ((b (F.π x)).trans (factor_value (splitClock s) (flat s) (invisible s u h m) φ (kills s u h m) x)))
  refine ⟨e,⟨?_,labels s t a r q u v h m n c (fun _ _ => (tag _ _).mp)⟩,R,rs,rl,?_⟩
  · intro v'
    obtain ⟨x,rfl⟩ := projects φ v'
    obtain ⟨y,g⟩ := projects ψ (e (projectDefect φ x))
    rw [← g]
    exact p x y g.symm
  · refine take_time s t y (fun x z τ r => ?_)
    have j : Paired φ ψ e x z := (tag _ _).mpr (by
      apply T.f.injective
      rw [show α = S.lift T w from rfl,S.lifted]
      exact Prod.ext τ r.2)
    exact ⟨p x z j,j,τ,r.1⟩

end Reduction
end ReturnComparison.Gaussian
