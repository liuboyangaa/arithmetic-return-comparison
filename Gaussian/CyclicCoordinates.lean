import Gaussian.CyclicWeil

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
theorem at_place (U : Subgroup GQ) (x : L.Z) :
    (s.f x).2 ∈ pre (splitClock s).γ U ↔ x ∈ pre L.gal U := by
  change (splitClock s).γ ((splitClock s).f x).2 ∈ U ↔ L.gal x ∈ U
  exact Iff.of_eq (congrArg (fun y => y ∈ U) ((splitClock s).gal x))

def coordinates (U : Subgroup GQ) :
    pre L.gal U ≃ₜ* Time × (pre (splitClock s).γ U) :=
  ContinuousMulEquiv.mk' (Homeomorph.mk
    { toFun := fun z => ((s.f z).1, ⟨(s.f z).2,(at_place s U z).mpr z.2⟩)
      invFun := fun y => ⟨s.f.symm (y.1,y.2.1), (at_place s U _).mp
        (by rw [s.f.apply_symm_apply];exact y.2.2)⟩
      left_inv := fun z => Subtype.ext (s.f.symm_apply_apply _)
      right_inv := fun y => by
        apply Prod.ext
        · change (s.f (s.f.symm (y.1,y.2.1))).1 = y.1
          rw [s.f.apply_symm_apply]
        · apply Subtype.ext
          change (s.f (s.f.symm (y.1,y.2.1))).2 = y.2.1
          rw [s.f.apply_symm_apply] }
    (by exact ((s.f.continuous.comp continuous_subtype_val).fst.prodMk
      ((s.f.continuous.comp continuous_subtype_val).snd.subtype_mk _)))
    (by
      have c : Continuous (fun z : Time × pre (splitClock s).γ U =>
          (z.1,(z.2.val : Native.factor s))) := by fun_prop
      exact (s.f.symm.continuous.comp c).subtype_mk _))
    (fun x y => Prod.ext (congrArg (fun p : Time × Native.factor s => p.1) (map_mul s.f x.1 y.1))
      (Subtype.ext (congrArg (fun p : Time × Native.factor s => p.2) (map_mul s.f x.1 y.1))))

def extend (U : Subgroup GQ) (w : pre (splitClock s).γ U ≃ₜ* pre (splitClock t).γ U) :
    pre L.gal U ≃ₜ* pre M.gal U :=
  (coordinates s U).trans ((ContinuousMulEquiv.mk'
    ((Homeomorph.refl Time).prodCongr w.toHomeomorph)
      (fun x y => Prod.ext rfl (map_mul w x.2 y.2))).trans (coordinates t U).symm)

theorem extended {U : Subgroup GQ} (w : pre (splitClock s).γ U ≃ₜ* pre (splitClock t).γ U)
    (z : pre L.gal U) : t.f (extend s t U w z).val =
      ((s.f z.val).1,(w (coordinates s U z).2).val) :=
  t.f.apply_symm_apply _

end Reduction
end ReturnComparison.Gaussian
