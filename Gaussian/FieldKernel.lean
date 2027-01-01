import Gaussian.OpenFields
import Gaussian.PushClosed
import Gaussian.WeilMixedComparison
import Gaussian.WeilQuotients
import GaussianModel.Foundations.Motives.Arithmetic.FrobeniusInertia

/-! Relate the original intersection of closed commutators to the
intrinsic compact derived group. Only the necessary direction of the
original kernel condition is needed. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GeneralLinearForms.Unique (Cpt Der Hilbert pre IsOpenNormal)
open GaussianFoundations
open GaussianFoundations.Motives (GalQ)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open LocalLanglandsTheory NumberField Function
open Parameters Realization OpenGroups
variable {W : Candidate} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
    {D D' : LocalLanglandsTheory.Datum} {A B : Cpt}
    (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
    {φ : D.Z →ₜ* W.W} {φ' : D'.Z →ₜ* W.W}

def KilledBelow (D : Datum) (φ : D.Z →ₜ* W.W) : Prop :=
  ∀ z, φ z = 1 → ∀ (E : Type) [Field E] [NumberField E] (j : E →+* Qb),
    z ∈ (⁅fieldGroup D j,fieldGroup D j⁆ : Subgroup D.Z).topologicalClosure

def compactPart : D'.Z →ₜ* B :=
  (ContinuousMonoidHom.snd _ _).comp (T.f : D'.Z →ₜ* Time × B)

theorem kernel_derived (g : GeneralLinearForms.Unique.Over T.γ)
    (t : ∀ z, W.gal (φ' z) = D'.gal z) (l : KilledBelow D' φ')
    {z : D'.Z} (u : φ' z = 1) : (T.f z).2 ∈ Der B := by
  have r : T.γ (T.f z).2 = 1 := by rw [T.gal,← t,u,map_one]
  apply (derived_iff (Γ := { G := GalQ }) centres g r).mpr
  intro U o
  have := o.1
  obtain ⟨a,_,e⟩ := GalQ.fixedField_spec U o.2
  let E := IntermediateField.fixedField U
  let i := algebraMap E Qb
  refine push_closed (compactPart T) ?_ (l z u E i)
  intro y m
  change T.γ (T.f y).2 ∈ U
  rw [T.gal,← e, IntermediateField.mem_fixingSubgroup_iff]
  exact fun x h => m ⟨x,h⟩

theorem derived_kernel (g : GeneralLinearForms.Unique.Over T.γ)
    (h : W.IsWeil) (t : ∀ z, W.gal (φ' z) = D'.gal z)
    {x : B} (m : x ∈ Der B) : φ' (sec T x) = 1 := by
  apply h.limit
  intro E _ _ j
  apply ((h.abelian _ j).ker _).mpr
  refine push_closed (φ'.comp (sec T)) ?_ m
  intro a k
  have y : T.γ a = 1 := by
    change a ∈ GeneralLinearForms.Unique.componentMapKernel T.γ
    rw [← component_eq (Γ := { G := GalQ }) g]
    exact k
  apply neutral_sub
  change W.gal (φ' (sec T a)) = 1
  rw [t,← T.gal,sec_val]
  exact y

end WeilDescent

end ReturnComparison.Gaussian
