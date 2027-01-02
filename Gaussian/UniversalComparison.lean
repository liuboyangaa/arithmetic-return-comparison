import Gaussian.UniversalCatalogue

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


theorem compare (a : Foundations ℚ) (r : FiniteLaws L ℚ) (q : FiniteLaws M ℚ)
    (u : Shape.Shape L) (v : Shape.Shape M)
    (h : W.IsWeil) (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ) :
    ∃ (_ : (defect φ).Normal) (_ : (defect ψ).Normal)
      (e : L.Z ⧸ defect φ ≃ₜ* M.Z ⧸ defect ψ),
      (∀ z, toWeil ψ (e z) = toWeil φ z) ∧
      (∀ x y, Paired φ ψ e x y →
        ψ y = φ x ∧ M.gal y = L.gal x ∧ (t.f y).1 = (s.f x).1) ∧
      (∀ c : Time, Paired φ ψ e (s.f.symm (c,1)) (t.f.symm (c,1))) ∧
      Catalogue φ ψ e := by
  have d := defect_normal u h m
  have j := defect_normal v h n
  obtain ⟨i,k,w,c,b⟩ := over_weil s t a r q u v h m n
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
  refine ⟨d,j,e,?_,?_,?_,labels s t a r q u v h m n c (fun _ _ => (tag _ _).mp)⟩
  · intro v'
    obtain ⟨x,rfl⟩ := projects φ v'
    obtain ⟨y,g⟩ := projects ψ (e (projectDefect φ x))
    rw [← g]
    exact p x y g.symm
  · intro x y g
    have l := p x y g
    refine ⟨l,((original_link M n).gal y).symm.trans
      ((congrArg W.gal l).trans ((original_link L m).gal x)),?_⟩
    exact (congrArg (fun v => (T.f v).1) ((tag x y).mp g).symm).trans
      (congrArg Prod.fst (S.lifted T w (F.π x)))
  · intro x
    apply (tag _ _).mpr
    apply T.f.injective
    rw [show α = S.lift T w from rfl,S.lifted]
    change (((s.f (s.f.symm _)).1),w (QuotientGroup.mk (s.f (s.f.symm _)).2)) =
      ((t.f (t.f.symm _)).1, QuotientGroup.mk (t.f (t.f.symm _)).2)
    simp
    exact Prod.ext rfl (map_one w)

end Reduction
end ReturnComparison.Gaussian
