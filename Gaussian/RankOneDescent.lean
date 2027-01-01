import Gaussian.FieldArtin

/-! Rank-one descent on the compact subgroup, also for non-normal fields. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GeneralLinearForms.Unique (Cpt Der Hilbert pre IsOpenNormal componentMapKernel)
open GaussianFoundations
open GaussianFoundations.Motives (GalQ Qbar)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open LocalLanglandsTheory NumberField Function Topology Subgroup
open Parameters Realization OpenGroups
open scoped Classical
variable {W : Candidate} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
    {D : LocalLanglandsTheory.Datum} {A : Cpt}
    (S : Parameters.Clock D A) {φ : D.Z →ₜ* W.W}

open GaussianFoundations.Ideles (Class)

theorem rank_one_descent (h : W.IsWeil)
    (t : ∀ z, W.gal (φ z) = D.gal z) (q : Surjective φ) (p : IsProperMap φ)
    (k : KilledBelow D φ) {V : Subgroup A} (o : IsOpen (V : Set A))
    (j : ∀ z, φ z ∈ W.sub i ↔ (S.f z).2 ∈ V) (η : V →ₜ* Circle) :
    ∃ χ : Class K →ₜ* Circle, ∀ z (x : V), (S.f z).2 = x.val →
      χ (W.artin i (φ z)) = η x := by
  let U := above (D := D) φ i
  let f : U →ₜ* V := ⟨((compactPart S).toMonoidHom.comp U.subtype).codRestrict _
    (fun z => (j z).mp z.property),
    ((compactPart S).continuous.comp continuous_subtype_val).subtype_mk _⟩
  let a := toClass (D := D) h φ i
  have r (z : U) (m : a z = 1) : (η.comp f) z = 1 := by
    have w := ((h.abelian _ i).ker (φ z)).mp ⟨z.2,m⟩
    have d := pull_derived φ p.isClosedMap (map_field t q i) (fun x u => k x u _ i) w
    apply on_commutator (G := A) o η (f z)
    exact push_closed (compactPart S) (fun y l => (j y).mp ((at_artin t i y).mpr l)) d
  obtain ⟨χ,c⟩ := descend_circle a (class_onto h q i) (class_proper h p i).isClosedMap
    (η.comp f) r
  refine ⟨χ,fun z x e => ?_⟩
  let y : U := ⟨z,(j z).mpr (e.symm ▸ x.2)⟩
  exact (c y).trans (congrArg η (show f y = x from Subtype.ext e))

end WeilDescent

end ReturnComparison.Gaussian
