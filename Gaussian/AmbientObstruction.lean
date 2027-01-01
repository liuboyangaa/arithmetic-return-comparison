import Gaussian.UnitTest

/-! A necessary loss of ambient endomorphisms in passing to
a tensor category. We even allow the interval to vary by object. -/
noncomputable section
namespace ReturnComparison.Gaussian
open CategoryTheory CategoryTheory.MonoidalCategory
open scoped MonoidalCategory
namespace MatrixObstruction
variable {C A : Type*} [Category C] [Category A] [MonoidalCategory C]
open GaussianFoundations

variable {L : Lin} [World L] {ι : Type} [Finite ι] {D : ι → L.Div}
    {F : Set (L.Sub ι)} {R : Type*} [Ring R]

theorem universal (h : TopologicalSpace.IsSeparable F) (q : keep D F →+* R) :
    HasBlock R := (block D h).map q

theorem any_interval (X Y : L.Sub ι) (q : keep D {X,Y} →+* R) :
    HasBlock R :=
  universal (Set.toFinite {X,Y}).countable.isSeparable q

/-- There is room for arbitrary additional endomorphisms or relations. -/
def AdmitsAmbient (R : Type*) [Ring R] : Prop :=
  ∃ (L : Lin) (_ : World L) (ι : Type) (_ : Finite ι)
    (D : ι → L.Div) (F : Set (L.Sub ι)), TopologicalSpace.IsSeparable F ∧
      Nonempty (keep D F →+* R)

theorem no_equivalence [Preadditive A] [Nontrivial (End (𝟙_ C))]
    (h : ∀ a : A, AdmitsAmbient (End a)) : IsEmpty (A ≌ C) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨L,_,ι,_,D,F,k,⟨q⟩⟩ := h (e.inverse.obj (𝟙_ C))
  exact no_full e.inverse (universal k q)

end MatrixObstruction
end ReturnComparison.Gaussian
