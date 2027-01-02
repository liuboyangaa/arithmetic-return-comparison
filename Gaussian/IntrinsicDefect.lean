import Gaussian.KernelIntersection
import Gaussian.ProjectKernel
import Gaussian.ReducedWeil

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


def defect {G : Type} [Group G] [TopologicalSpace G] (φ : G →ₜ* W.W) : Subgroup G :=
  (CentralKernel.invisible φ.toMonoidHom.ker).map φ.toMonoidHom.ker.subtype

theorem defect_eq (u : Shape.Shape L) (h : W.IsWeil) (m : W.IsQuotient L φ)
    [(flat s).Normal] :
    defect φ = (reduced s u h m).π.toMonoidHom.ker := by
  let e := kernel_equiv s u h m
  ext x
  change _ ↔ project (splitClock s) (flat s) x = 1
  refine Iff.trans ?_ (null (splitClock s) (flat s) x).symm
  constructor
  · rintro ⟨z,p,rfl⟩
    refine ⟨e.symm z,(CentralKernel.iff_invisible _).mp
      (CentralKernel.carry e.symm p),?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply z)
  · rintro ⟨z,p,rfl⟩
    let y : Der (Native.factor s) := ⟨z,p.1.2⟩
    exact ⟨e y,CentralKernel.carry e ((CentralKernel.iff_invisible y).mpr p),rfl⟩

theorem defect_le (φ : L.Z →ₜ* W.W) : defect φ ≤ φ.toMonoidHom.ker :=
  Subgroup.map_subtype_le _

theorem flat_normal : (flat s).Normal :=
  GeneralLinearForms.Unique.CentreP.normal_flat _

theorem defect_normal (u : Shape.Shape L) (h : W.IsWeil) (m : W.IsQuotient L φ) :
    (defect φ).Normal := by
  obtain ⟨s⟩ := u.split
  have := flat_normal s
  rw [defect_eq s u h m]
  exact (inferInstance : (reduced s u h m).π.toMonoidHom.ker.Normal)

end Reduction
end ReturnComparison.Gaussian
