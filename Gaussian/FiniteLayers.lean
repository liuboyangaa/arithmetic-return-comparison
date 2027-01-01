import Gaussian.PlaceLimit
import Gaussian.Finite

/-! Build enough genuine finite quotient covers and calculate their
common kernel. No assumption on a preselected exhausting sequence. -/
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

variable {a : φ.PresentsCover N α}

namespace Layer

open GaussianFoundations.Motives (HasReadings)
variable (a)

abbrev FiniteIndex (a : φ.PresentsCover N α) :=
  {A : Layer a // Finite A.group.ker}

def finiteSystem (i : FiniteIndex a) : Layer a := i.val

theorem make_layer (U : Subgroup Z) [U.Normal]
    (cl : IsClosed (U : Set Z)) (le : U ≤ Z.ker) :
    ∃ A : Layer a, A.ker = U := by
  let q := Onto.ofHom (Z.toQuotient U cl le)
  obtain ⟨M,r⟩ := exists_quotient N q
  obtain ⟨_,_,_,_,b⟩ := exists_presentsCover M
  exact ⟨ofRestriction a b r,Subgroup.ext fun _ => Flow.toQuotient_eq_one⟩

omit [Integers.Large Λ] in
theorem finite_kernel {U : Subgroup Z} {G : Type} [Group G] [Finite G]
    (f : Z.ker →* G) (e : ∀ z : Z.ker, z.val ∈ U ↔ f z = 1)
    (A : Layer a) (k : A.ker = U) : Finite A.group.ker := by
  choose g u using atZero_surjective A.proj
  refine Finite.of_injective (fun y => f (g y)) fun y y' eq => ?_
  have m := (e ((g y)⁻¹ * g y')).mpr (by simp [eq])
  rw [← k] at m
  have l : atZero A.proj ((g y)⁻¹ * g y') = 1 := Subtype.ext m
  simpa [u,inv_mul_eq_one] using l

theorem finite_layer_of_kernel {G : Type} [Group G] [Finite G]
    (U : Subgroup Z) [U.Normal] (cl : IsClosed (U : Set Z)) (le : U ≤ Z.ker)
    (f : Z.ker →* G) (e : ∀ z : Z.ker, z.val ∈ U ↔ f z = 1) :
    ∃ A : FiniteIndex a, A.val.ker = U := by
  obtain ⟨A,k⟩ := make_layer a U cl le
  exact ⟨⟨A,finite_kernel a f e A k⟩,k⟩

theorem finite_directed : DirectedFields (finiteSystem a) := by
  rintro ⟨A,m⟩ ⟨B,n⟩
  let f := (atZero A.proj).toMonoidHom.prod (atZero B.proj).toMonoidHom
  have u : A.ker ≤ Z.ker := fun z (m : A.proj z = 1) => by
    change Z.pos z = 0
    rw [← A.proj.pos_hom,m]
    simp
  have : A.ker.Normal := MonoidHom.normal_ker _
  have : B.ker.Normal := MonoidHom.normal_ker _
  obtain ⟨C,k⟩ := finite_layer_of_kernel a (A.ker ⊓ B.ker)
    (A.compact.isClosed.inter B.compact.isClosed) (inf_le_left.trans u) f
    (fun z => ⟨fun e => Prod.ext (Subtype.ext e.1) (Subtype.ext e.2),
      fun e => ⟨congrArg (fun p : A.group.ker × B.group.ker => p.1.val) e,congrArg (fun p : A.group.ker × B.group.ker => p.2.val) e⟩⟩)
  exact ⟨C,field_mono (k.le.trans inf_le_left),field_mono (k.le.trans inf_le_right)⟩

theorem finite_test (t : Level GalQ) (γ : Z →ₜ* GalQ) :
    ∃ A : FiniteIndex a, ∀ z : Z, z ∈ A.val.ker ↔ Z.pos z = 0 ∧ t.q (γ z) = 1 := by
  let F := t.q.comp γ.toMonoidHom
  have cl : IsClosed (F.ker : Set Z) := F.ker.isClosed_of_isOpen
    ((t.fibre 1).preimage γ.continuous)
  obtain ⟨A,k⟩ := finite_layer_of_kernel a (Z.ker ⊓ F.ker)
    (Z.isCompact_ker.isClosed.inter cl) inf_le_left (F.comp Z.ker.subtype)
    (fun z => ⟨fun m => m.2,fun m => ⟨z.2,m⟩⟩)
  exact ⟨A,fun z => by rw [k]; rfl⟩

theorem finite_nonempty : Nonempty (FiniteIndex a) := by
  let t : Level GalQ := ⟨Unit,1,fun b => by simp [Subsingleton.elim b ()]⟩
  exact (finite_test a t 1).nonempty

theorem finite_residual [HasReadings Λ] (h : CoversGal N γ) (z : Z) :
    z ∈ ⨅ i : FiniteIndex a, (finiteSystem a i).ker ↔ Z.pos z = 0 ∧ γ z = 1 := by
  rw [Subgroup.mem_iInf]
  constructor
  · intro m
    obtain ⟨A⟩ := finite_nonempty a
    have k : A.val.proj z = 1 := m A
    refine ⟨by rw [← A.val.proj.pos_hom,k]; simp,?_⟩
    by_contra n
    obtain ⟨t,w⟩ := levels_separate _ _ n
    obtain ⟨B,e⟩ := finite_test a t γ
    exact w (((e z).mp (m B)).2.trans (map_one t.q).symm)
  · rintro ⟨p,e⟩ ⟨A,w⟩
    have : DiscreteTopology A.group.ker := Finite.instDiscreteTopology
    exact kill_component A.proj ((cover_components h _).mp e) p

end Layer

end ReturnComparison.Gaussian
