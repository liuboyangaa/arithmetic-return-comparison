import Gaussian.FieldCoordinates

/-! Actual centered simple objects and their attachments on a single
field. The extension outside the field subgroup plays no role in the
predicate or in the detection argument. -/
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

instance sliceCompact (i : K →+* Qb) : CompactSpace (slice T i) :=
  Cpt.cpt (slice T i)

def fieldMatrix (ρ : URep (Flow.prod (slice T i))) (z : fieldGroup D' i) :
    LocalLanglandsTheory.Mat (Fintype.card ρ.ι) :=
  Matrix.reindexAlgEquiv ℂ ℂ (Fintype.equivFin ρ.ι)
    (ρ.hom (Flow.inr (slice T i) (atCompact T i z)))

def localCentered (ρ : URep (Flow.prod (slice T i))) (z : D'.Z) :
    LocalLanglandsTheory.Mat (Fintype.card ρ.ι) :=
  if h : z ∈ fieldGroup D' i then fieldMatrix T ρ ⟨z,h⟩ else 1

theorem local_val (ρ : URep (Flow.prod (slice T i))) (z : fieldGroup D' i) :
    localCentered T ρ z.val = fieldMatrix T ρ z := dite_eq_left z.2

theorem local_trace (ρ : URep (Flow.prod (slice T i))) (z : fieldGroup D' i) :
    ρ.char (Flow.inr (slice T i) (atCompact T i z)) = (fieldMatrix T ρ z).trace :=
  ((Fintype.equivFin ρ.ι).symm.sum_comp _).symm

theorem local_rep (ρ : URep (Flow.prod (slice T i))) :
    D'.IsRep i (localCentered T ρ) := by
  constructor
  · exact (local_val T ρ 1).trans (by simp [fieldMatrix])
  · intro x y k l
    let u : fieldGroup D' i := ⟨_,k⟩
    let v : fieldGroup D' i := ⟨_,l⟩
    change localCentered T ρ (u*v : fieldGroup D' i).val =
      localCentered T ρ u.val * localCentered T ρ v.val
    rw [local_val, local_val, local_val]
    simp [fieldMatrix]
  · intro g m
    let j := Fintype.equivFin ρ.ι
    let v : fieldGroup D' i := ⟨g,m⟩
    let z := Flow.inr (slice T i) (atCompact T i v)
    rw [show localCentered T ρ g = fieldMatrix T ρ v from local_val T ρ v]
    have t : Matrix.conjTranspose (fieldMatrix T ρ v) = Matrix.reindexAlgEquiv ℂ ℂ j (ρ.hom z⁻¹) := by
      rw [ρ.unitary]
      rfl
    rw [t]
    change _ * Matrix.reindexAlgEquiv ℂ ℂ j (ρ.hom z) = _
    rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
  · apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (Set.domRestrict (fieldGroup D' i : Set D'.Z) (localCentered T ρ))
    rw [show Set.domRestrict (fieldGroup D' i : Set D'.Z) (localCentered T ρ) =
        fieldMatrix T ρ from funext (local_val T ρ)]
    exact (ρ.continuous.comp ((Flow.inr (slice T i)).continuous.comp
      (atCompact T i).continuous)).matrix_reindex (Fintype.equivFin ρ.ι) (Fintype.equivFin ρ.ι)

def FieldLabels (e : fieldGroup D i ≃ₜ* fieldGroup D' i) : Prop :=
  ∀ ρ : URep (Flow.prod (slice T i)), ρ.Irreducible →
    ∀ Y : RamanujanSelberg.RealIsobaricSum K, D'.Attached i (localCentered T ρ) Y →
      ∃ σ : D.Z → LocalLanglandsTheory.Mat (Fintype.card ρ.ι), D.Attached i σ Y ∧
        ∀ z : fieldGroup D i, σ z.val = fieldMatrix T ρ (e z)

end WeilDescent

end ReturnComparison.Gaussian
