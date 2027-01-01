import Gaussian.Punctured

/-! An actual determining class of observations for any directed
tower whose common kernel is exactly the kernel of the target. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory Filter Topology Set
open GaussianFoundations
open GaussianFoundations.Motives.Conductors (Setting)
open QuaternionForms.Cone
open scoped ENNReal

variable {Z : Flow} {γ : Z →ₜ* GalQ} {κ : Measure Z}
  {D : Spot → Subgroup Z} {μ : Spot → Measure Z}
  {S : Zeros.Spectrum Z} {E : Zeros.Energy Z}
  {p : Nat.Primes} {j : ℕ} {v : AlgebraicPrime}

open QuaternionForms QuaternionForms.Translations GaussianFoundations.Laurent

variable {L : Type} [CField L] {α : Translations L Z} {o : α.Place}

open GaussianFoundations.Integers
open GaussianFoundations.Motives.GaloisCurveConstruction
open GaussianFoundations.Motives (Onto)

variable {Λ : Lin} [World Λ] [Integers.Large Λ] {Θ : Theta Λ} {N : Cover Θ Z}
  {φ : OpsIn L Λ}
  {Y : Flow} {K : Type} [CField K] {β : Translations K Y} {ψ : OpsIn K Λ}
  {M : Cover Θ Y} {q : Onto Z Y} {i : K →ₒ L}

variable {x : α.Place} {y : β.Place} {spot : Spot}

variable {A : y.Completion} {B : x.Completion}

namespace Layer

variable {a : φ.PresentsCover N α} {I : Type*} (J : I → Layer a) (q : Onto Z Y)

def observations : Set (Set Y) :=
  {U | ∃ (i : I) (V : Set (J i).group), IsOpen V ∧ 1 ∉ V ∧ q ⁻¹' U = (J i).proj ⁻¹' V}

def Separates : Prop :=
  ∀ z w, q z = q w ↔ groupProfile J z = groupProfile J w

omit [Integers.Large Λ] in
theorem obs_open {U : Set Y} (h : U ∈ observations J q) : IsOpen U ∧ 1 ∉ U := by
  obtain ⟨i,V,o,n,e⟩ := h
  refine ⟨q.isOpenQuotientMap.isQuotientMap.isOpen_preimage.mp
    (by rw [e]; exact o.preimage (J i).proj.hom.continuous),fun b => n ?_⟩
  have c : (1:Z) ∈ q ⁻¹' U := by change q.hom 1 ∈ U; rwa [map_one]
  rw [e] at c
  change (J i).proj.hom 1 ∈ V at c
  rwa [map_one] at c

theorem obs_inter (d : DirectedFields J) {U V} (b : U ∈ observations J q)
    (c : V ∈ observations J q) : U ∩ V ∈ observations J q := by
  obtain ⟨i,S,o,n,e⟩ := b
  obtain ⟨j,T,p,m,f⟩ := c
  obtain ⟨k,l,r⟩ := d i j
  obtain ⟨π,t⟩ := exists_restricts (J k).lower (J i).lower l
  obtain ⟨ρ,u⟩ := exists_restricts (J k).lower (J j).lower r
  refine ⟨k,π ⁻¹' S ∩ ρ ⁻¹' T,
    (o.preimage π.hom.continuous).inter (p.preimage ρ.hom.continuous),
    fun w => n ((map_one π.hom) ▸ (show π.hom 1 ∈ S from w.1)),?_⟩
  rw [preimage_inter,e,f]
  ext z
  simp only [mem_inter_iff,mem_preimage,proj_comp t,proj_comp u]

theorem observation_basis [Nonempty I] (d : DirectedFields J) (k : Separates J q) :
    PuncturedBasis (observations J q) := by
  refine ⟨fun _ => obs_open J q,fun _ u _ v => obs_inter J q d u v,?_⟩
  intro U o n y b
  obtain ⟨z,rfl⟩ := q.surjective y
  let S := (q ⁻¹' U)ᶜ
  have c : IsClosed S := (o.preimage q.hom.continuous).isClosed_compl
  have t : ∃ j, (J j).proj z ∉ (J j).proj '' S := by
    by_contra! e
    obtain ⟨w,l,r⟩ := lift_closed J d c (groupProfile J z) e
    exact l (show q w ∈ U by rw [(k _ _).mpr r]; exact b)
  obtain ⟨j,m⟩ := t
  let V := ((J j).proj '' S)ᶜ
  let W := (J j).proj ⁻¹' V
  have f : q ⁻¹' (q '' W) = W := by
    refine Subset.antisymm ?_ (subset_preimage_image _ _)
    rintro u ⟨w,h,e⟩
    have r : (J j).proj w = (J j).proj u :=
      congrFun (congrArg Subtype.val ((k _ _).mp e)) j
    exact (show (J j).proj u ∈ V from r ▸ (show (J j).proj w ∈ V from h))
  refine ⟨q '' W,⟨j,V,((J j).proj.isProperMap.isClosedMap S c).isOpen_compl,
    ?_,f⟩,⟨z,m,rfl⟩,?_⟩
  · intro l
    exact l ⟨1,by change q.hom 1 ∉ U; rwa [map_one],map_one (J j).proj.hom⟩
  · rintro _ ⟨u,h,rfl⟩
    exact Classical.byContradiction fun l => h ⟨u,l,rfl⟩

end Layer

end ReturnComparison.Gaussian
