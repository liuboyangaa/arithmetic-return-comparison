import Gaussian.ExtensionOrbit

/-! Simultaneous interpolation on arbitrary families of points. The
test permits a new exact rational comparison for each finite set of
points. Closed conditions also cover prescribed cosets and finite
quotients. -/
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

open GaussianFoundations.Zeros (URep)
open scoped Classical

variable {e v : fieldGroup D i ≃ₜ* fieldGroup D' i}
    {f : D.Z ≃ₜ* D'.Z} {w : A ≃ₜ* B}

open Set

include T in
theorem kernel_compact (l : KilledBelow D' φ') :
    IsCompact {z | φ' z = 1} := by
  apply IsCompact.of_isClosed_subset (isCompact_range (sec T).continuous)
    (isClosed_eq φ'.continuous continuous_const)
  intro z u
  exact ⟨(T.f z).2,T.f.injective ((sec_val T _).trans (Prod.ext (no_time T l u).symm rfl))⟩

def Admissible (D D' : Datum) (φ : D.Z →ₜ* W.W) (φ' : D'.Z →ₜ* W.W)
    (f : D.Z ≃ₜ* D'.Z) : Prop :=
  RationalComparison D D' f ∧ ∀ z, φ' (f z) = φ z

theorem finite_constraints {ι : Type*} (x : ι → D.Z) (Y : ι → Set D'.Z)
    (cl : ∀ a, IsClosed (Y a))
    (h : W.IsWeil) (t : ∀ z, W.gal (φ' z) = D'.gal z)
    (l : KilledBelow D' φ') (o : GeneralLinearForms.Unique.Over T.γ)
    (b : Hilbert B) (j : CentralKernel.Separated (Der B))
    (k : D.Laws baseQ) (k' : D'.Laws baseQ)
    (c : Admissible D D' φ φ' f) :
    (∃ g, Admissible D D' φ φ' g ∧ ∀ a, g (x a) ∈ Y a) ↔
      ∀ s : Finset ι, ∃ g, Admissible D D' φ φ' g ∧ ∀ a ∈ s, g (x a) ∈ Y a := by
  constructor
  · rintro ⟨g,r,p⟩ s
    exact ⟨g,r,fun a _ => p a⟩
  intro w
  let C (a : ι) : Set D'.Z := {d | d * f (x a) * d⁻¹ ∈ Y a}
  have u (a : ι) : IsClosed (C a) :=
    (cl a).preimage (show Continuous fun d : D'.Z => d * f (x a) * d⁻¹ by fun_prop)
  have v (s : Finset ι) : ({d | φ' d = 1} ∩ ⋂ a ∈ s, C a).Nonempty := by
    obtain ⟨g,r,q⟩ := w s
    obtain ⟨d,v,rfl⟩ := global_orbit T h t l o b j k k' c.1 c.2 r.1 r.2
    refine ⟨d,v,mem_iInter.mpr fun a => mem_iInter.mpr fun m => ?_⟩
    have y := q a m
    rw [translate_apply] at y
    exact y
  obtain ⟨d,p,r⟩ := (kernel_compact T l).inter_iInter_nonempty C u v
  obtain ⟨g,w,s,m⟩ := lift_inner t c.1 c.2 (show φ' d = 1 from p)
  refine ⟨g,⟨w,s⟩,fun a => ?_⟩
  rw [m]
  exact mem_iInter.mp r a

end WeilDescent

end ReturnComparison.Gaussian
