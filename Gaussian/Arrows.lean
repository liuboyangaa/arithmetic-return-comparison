import Gaussian.Interval
import GaussianModel.Foundations.Integers.Algebraic

/-! Morphisms on the Gaussian interval. We identify two partial field
embeddings if their values agree on the domain. The library's partial
embeddings are functions also defined on objects outside that domain. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Galois

variable {L : Lin} [World L] {K A B C : SubField L}

abbrev Elem (A : SubField L) (ι : Type) [Finite ι] := {X : L.Sub ι // A X}

structure FieldArrow (K A B : SubField L) where
  app : ∀ {ι : Type} [Finite ι], Elem A ι → Elem B ι
  isEmb : ∃ σ : PartialFieldEmb A L, ∀ (ι : Type) [Finite ι] (X : Elem A ι),
    (app X).val = σ X.val
  base_eq : ∀ (ι : Type) [Finite ι] (X : Elem A ι), K X.val → (app X).val = X.val

theorem arrow_ext {f g : FieldArrow K A B}
    (eq : ∀ (ι : Type) [Finite ι] (X : Elem A ι), (f.app X).val = (g.app X).val) : f = g := by
  have e : @f.app = @g.app := by
    funext ι _ X
    exact Subtype.ext (eq ι X)
  cases f
  cases g
  cases e
  rfl

def arrowId (K A : SubField L) : FieldArrow K A A where
  app x := x
  isEmb := ⟨(SitedFieldEmbedding.id L).toPartialFieldEmb A, fun _ _ _ => rfl⟩
  base_eq _ _ _ _ := rfl

def arrowComp (g : FieldArrow K B C) (f : FieldArrow K A B) : FieldArrow K A C where
  app X := g.app (f.app X)
  isEmb := by
    obtain ⟨σ, eq⟩ := f.isEmb
    obtain ⟨τ, same⟩ := g.isEmb
    have holds : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, A X → B (σ X) :=
      fun ι _ X m => (eq ι ⟨X,m⟩) ▸ (f.app ⟨X,m⟩).property
    refine ⟨τ.comp σ holds, fun ι _ X => ?_⟩
    rw [same, eq, PartialFieldEmb.comp_apply]
  base_eq ι _ X h := by
    have e := f.base_eq ι X h
    exact (g.base_eq ι _ (e.symm ▸ h)).trans e

variable {Θ : Integers.Theta L} (M : Cover Θ (.prod GalQ))

abbrev layer [Integers.Large L] (F : IntermediateField ℚ Qbar) : SubField L := (intervalIso M F).val

/-- The upstream action is a right action. Use the inverse to act on
Gaussian objects in the same direction as left field automorphisms. -/
def travel (g : GalQ) : PartialFieldEmb M.field L := arithmeticExtension M g⁻¹

variable {ι : Type} [Finite ι] {X : L.Sub ι}

theorem travel_mul (g h : GalQ) (m : M.field X) :
    travel M (g * h) X = travel M g (travel M h X) := by
  unfold travel
  rw [mul_inv_rev, (arithmeticExtension M).mul_apply _ _ m]

theorem travel_one (m : M.field X) : travel M 1 X = X := by
  unfold travel
  rw [inv_one, (arithmeticExtension M).one_apply m]

theorem travel_mem (g : GalQ) (m : M.field X) : M.field (travel M g X) :=
  (arithmeticExtension M).mem _ m

variable [Integers.Large L]

theorem extends_arrow {F : IntermediateField ℚ Qbar} (b : FieldArrow Θ.field (layer M F) B) :
    ∃ g : GalQ, ∀ (ι : Type) [Finite ι] (X : Elem (layer M F) ι),
      (b.app X).val = travel M g X.val := by
  obtain ⟨σ, eq⟩ := b.isEmb
  have : CompactSpace F.fixingSubgroup :=
    isCompact_iff_compactSpace.mp (InfiniteGalois.fixingSubgroup_isClosed F).isCompact
  let E := arithmeticExtension M
  let D : GalExt (layer M F) M.field F.fixingSubgroup := subExt E F.fixingSubgroup
  have le : Θ.field ≤ layer M F := (intervalIso M F).property.1
  have sub : layer M F ≤ M.field := (intervalIso M F).property.2
  obtain ⟨Ω, _, _, j, τ, ext⟩ := (Integers.facts D (Θ.constants_le.trans le)).extend σ
  obtain ⟨g, k⟩ := E.conjugate (j.toPartialFieldEmb _) τ (by
    intro ι _ X m
    have e := b.base_eq ι ⟨X,le m⟩ m
    rw [eq] at e
    rw [ext (le m), show σ X = X from e]
    rfl)
  refine ⟨g⁻¹, fun ι _ X => ?_⟩
  rw [eq, travel, inv_inv]
  exact j.eq_iff.mp ((ext X.property).symm.trans (k (sub X.property)))

end ReturnComparison.Gaussian
