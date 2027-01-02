import Gaussian.QuotientOver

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
    {L M : Langlands} {A B : Cpt} {p : Nat.Primes} {d m : ℕ}
    {P : Isobaric K} {x : L.Z} {σ : GQ}


open GeneralLinearForms.Unique (St_weil)
open GeneralLinearForms.MainStatements₂.LanglandsGroupUniqueness (TateLifts IsModel)
variable (s : Shape.Splitting L) (t : Shape.Splitting M)
    {φ : L.Z →ₜ* W.W} {ψ : M.Z →ₜ* W.W}


open GeneralLinearForms.Unique (componentMapKernel Over)
open OpenGroups
variable (v : Shape.Shape M) (h : W.IsWeil) (n : W.IsQuotient M ψ) [(flat t).Normal]

abbrev barClock : Parameters.Clock (reduced t v h n).datum (compactQuotient t) :=
  reducedClock t v h n

include v h n in
theorem quotient_separated : CentralKernel.Separated (Der (compactQuotient t)) := by
  let R := reduced t v h n
  let T := barClock t v h n
  let B := compactQuotient t
  let θ := reducedWeil t v h n
  have x := quotient_over t v h n
  have y := quotient_gal t v h n
  have b := quotient_below t v h n
  have d : CentralKernel.Separated θ.toMonoidHom.ker :=
    separated R.π R.surj (project_open (splitClock t) (flat t)) (φ := ψ) (ψ := θ)
      (factor_value (splitClock t) (flat t) (invisible t v h n) ψ (kills t v h n))
      (defect_eq t v h n).symm
  let f : Der B →ₜ* θ.toMonoidHom.ker :=
    ⟨((sec T).toMonoidHom.comp (Der B).subtype).codRestrict _
        (fun z => derived_kernel (B := B) T x h y z.2),
      ((sec T).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have a : Surjective f := by
    intro z
    refine ⟨⟨(T.f z.val).2,kernel_derived (B := B) T x y b z.2⟩,?_⟩
    exact Subtype.ext (T.f.injective ((sec_val T _).trans (Prod.ext (no_time (B := B) T b z.2).symm rfl)))
  intro z r
  have l : f z ≠ 1 := by
    intro p
    have e : sec T z.val = 1 := congrArg Subtype.val p
    apply r
    exact Subtype.ext (congrArg Prod.snd ((sec_val T z.val).symm.trans
      ((congrArg T.f e).trans (map_one T.f))))
  obtain ⟨H,_,_,_,_,π,u,c,k⟩ := d _ l
  exact ⟨H,_,_,inferInstance,inferInstance,π.comp f,u.comp a,c,k⟩

end Reduction
end ReturnComparison.Gaussian
