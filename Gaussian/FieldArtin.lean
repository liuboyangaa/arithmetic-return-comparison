import Gaussian.DescendCircle

/-! All compact rank-one characters at each field come from its
idèle classes. Only a proper surjection and one inclusion of kernels
are required, with no automorphic correspondence. -/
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

omit [NumberField K] in
theorem at_artin (t : ∀ z, W.gal (φ z) = D.gal z) (i : K →+* Qb) (z : D.Z) :
    φ z ∈ W.sub i ↔ z ∈ fieldGroup D i := by
  rw [sub_iff,t]
  rfl

omit [NumberField K] in
theorem map_field (t : ∀ z, W.gal (φ z) = D.gal z) (q : Surjective φ) (i : K →+* Qb) :
    (fieldGroup D i).map φ.toMonoidHom = W.sub i := by
  ext w
  constructor
  · rintro ⟨x,m,rfl⟩
    exact (at_artin t i x).mpr m
  · intro k
    obtain ⟨x,rfl⟩ := q w
    exact ⟨x,(at_artin t i x).mp k,rfl⟩

abbrev above (φ : D.Z →ₜ* W.W) (i : K →+* Qb) : Subgroup D.Z :=
  (W.sub i).comap φ.toMonoidHom

def toClass (h : W.IsWeil) (φ : D.Z →ₜ* W.W) (i : K →+* Qb) :
    above (D := D) φ i →ₜ* Class K :=
  (recip h i).comp
    ⟨(φ.toMonoidHom.comp (above (D := D) φ i).subtype).codRestrict _ (fun z => z.property),
     (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem class_onto (h : W.IsWeil) (q : Surjective φ) (i : K →+* Qb) :
    Surjective (toClass (D := D) h φ i) := by
  intro c
  obtain ⟨u,n,e⟩ := (h.abelian _ i).onto c
  obtain ⟨x,rfl⟩ := q u
  exact ⟨⟨x,n⟩,e⟩

theorem class_proper (h : W.IsWeil) (p : IsProperMap φ) (i : K →+* Qb) :
    IsProperMap (toClass (D := D) h φ i) :=
  (h.abelian _ i).proper.comp (p.restrictPreimage (W.sub i))

end WeilDescent

end ReturnComparison.Gaussian
