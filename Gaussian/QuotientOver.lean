import Gaussian.UniversalComparison
import Gaussian.NativeDiagrams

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

abbrev compactQuotient : Cpt := by
  have : IsClosed (flat t : Set (Native.factor t)) := GeneralLinearForms.Unique.IsoP.flat_closed _
  exact { G := Native.factor t ⧸ flat t }

theorem quotient_over : Over (reducedClock t v h n).γ := by
  let S := splitClock t
  let T := reducedClock t v h n
  let p : Native.factor t → compactQuotient t := QuotientGroup.mk
  have e : (componentMapKernel T.γ : Set (compactQuotient t)) =
      p '' (componentMapKernel S.γ : Set (Native.factor t)) := by
    ext x
    obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective x
    constructor
    · exact fun a => ⟨y,a,rfl⟩
    · rintro ⟨z,b,r⟩
      exact r ▸ (show p z ∈ componentMapKernel T.γ from b)
  refine ⟨T.onto,?_⟩
  rw [e]
  exact (shape_over S v).2.image p QuotientGroup.continuous_mk.continuousOn

theorem quotient_below : KilledBelow (reduced t v h n).datum (reducedWeil t v h n) := by
  let R := reduced t v h n
  intro z a E _ _ j
  obtain ⟨x,rfl⟩ := R.surj z
  have k : ψ x = 1 := (factor_value (splitClock t) (flat t) (invisible t v h n) ψ (kills t v h n) x).symm.trans a
  exact push_closed R.π (fun y b => (R.subgroup j y).mpr b) (original_below M n x k E j)

theorem quotient_gal (x) : W.gal (reducedWeil t v h n x) = (reduced t v h n).datum.gal x :=
  factor_gal (splitClock t) (flat t) (invisible t v h n) ψ (kills t v h n) (original_link M n).gal x

include v h n in
theorem quotient_hilbert : Hilbert (compactQuotient t) := by
  let R := reduced t v h n
  let θ := reducedWeil t v h n
  have f (x) : θ (R.π x) = ψ x :=
    factor_value (splitClock t) (flat t) (invisible t v h n) ψ (kills t v h n) x
  have k : IsProperMap θ :=
    isProperMap_of_comp_of_surj R.π.continuous θ.continuous
      (by change IsProperMap (θ ∘ R.π);rw [show θ ∘ R.π = ψ from funext f];exact n.proper) R.surj
  exact weil_hilbert (A := compactQuotient t) (reducedClock t v h n) h (quotient_over t v h n)
    (quotient_gal t v h n)
    (factor_onto (splitClock t) (flat t) (invisible t v h n) ψ (kills t v h n) n.onto) k (quotient_below t v h n)

end Reduction
end ReturnComparison.Gaussian
