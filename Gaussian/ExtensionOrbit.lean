import Gaussian.ExtensionAmbiguity

/-! The set of global lifts of a given field map is a single orbit.
In particular the exact uniqueness test compares two intrinsic subgroups. -/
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

variable {g : D.Z ≃ₜ* D'.Z}

theorem global_orbit (h : W.IsWeil) (t : ∀ z, W.gal (φ' z) = D'.gal z)
    (l : KilledBelow D' φ') (o : GeneralLinearForms.Unique.Over T.γ)
    (b : Hilbert B) (j : CentralKernel.Separated (Der B))
    (k : D.Laws baseQ) (k' : D'.Laws baseQ)
    (c : RationalComparison D D' f) (p : ∀ z, φ' (f z) = φ z)
    (q : RationalComparison D D' g) (r : ∀ z, φ' (g z) = φ z) :
    ∃ y, φ' y = 1 ∧ g = translate f y := by
  let a := restrictTo g q.lies baseQ
  have n : FieldLabels T a :=
    field_labels_of_global T (of_laws k) (of_laws k') q (fun _ => rfl)
  obtain ⟨y,v,u⟩ := (field_orbit T (e := a) h t l o b j k k' c p).mp
    ⟨fun z => r _,n⟩
  refine ⟨y,v,?_⟩
  ext x
  rw [translate_apply]
  exact u ⟨x,base_mem D _⟩

omit [NumberField K] in
theorem extension_orbit (h : W.IsWeil) (t : ∀ z, W.gal (φ' z) = D'.gal z)
    (l : KilledBelow D' φ') (o : GeneralLinearForms.Unique.Over T.γ)
    (b : Hilbert B) (j : CentralKernel.Separated (Der B))
    (k : D.Laws baseQ) (k' : D'.Laws baseQ)
    (w : GlobalLift φ φ' e f) :
    GlobalLift φ φ' e g ↔ ∃ y ∈ fixedKernel D' φ' i, g = translate f y := by
  constructor
  · intro u
    obtain ⟨y,r,rfl⟩ := global_orbit T h t l o b j k k' w.2.2 w.2.1 u.2.2 u.2.1
    exact ⟨y,(translate_lifts t w r).mp u,rfl⟩
  · rintro ⟨y,r,rfl⟩
    exact (translate_lifts t w (fixed_iff.mp r).1).mpr r

omit [NumberField K] in
theorem unique_extension_iff (h : W.IsWeil) (t : ∀ z, W.gal (φ' z) = D'.gal z)
    (l : KilledBelow D' φ') (o : GeneralLinearForms.Unique.Over T.γ)
    (b : Hilbert B) (j : CentralKernel.Separated (Der B))
    (k : D.Laws baseQ) (k' : D'.Laws baseQ)
    (w : GlobalLift φ φ' e f) :
    (∀ g, GlobalLift φ φ' e g → g = f) ↔
      fixedKernel D' φ' i = fixedKernel D' φ' baseQ := by
  have u : translate f 1 = f := by ext z;simp [translate_apply]
  have eq (x : D'.Z) (r : φ' x = 1) :
      f = translate f x ↔ x ∈ fixedKernel D' φ' baseQ := by
    have m := translate_eq (f := f) (map_one φ') r
    rwa [u,inv_one,one_mul] at m
  constructor
  · intro z
    refine le_antisymm (fun x v => ?_) (fun x v => ?_)
    · have a := (fixed_iff.mp v).1
      exact (eq x a).mp (z _ ((translate_lifts t w a).mpr v)).symm
    · exact ⟨v.1,fun x _ => v.2 x (base_mem _ x)⟩
  · intro m g r
    obtain ⟨x,v,rfl⟩ := (extension_orbit T h t l o b j k k' w).mp r
    exact ((eq x (fixed_iff.mp v).1).mpr (m ▸ v)).symm

end WeilDescent

end ReturnComparison.Gaussian
