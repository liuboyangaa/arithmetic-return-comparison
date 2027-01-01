import Gaussian.Above

/-! An arbitrary family of genuine quotient covers of one cover.
The order used for the inverse limit is inclusion of original fields. -/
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

structure Layer (a : φ.PresentsCover N α) where
  group : Flow
  field : Type
  cf : CField field
  lower : Cover Θ group
  proj : Onto Z group
  acts : Translations field group
  present : OpsIn field Λ
  incl : field →ₒ L
  source : present.PresentsCover lower acts
  restricts : Restricts N lower proj
  agrees : OverMap φ present incl

attribute [instance] Layer.cf

namespace Layer

def ofRestriction (a : φ.PresentsCover N α) (b : ψ.PresentsCover M β)
    (r : Restricts N M q) : Layer a where
  group := Y
  field := K
  cf := inferInstance
  lower := M
  proj := q
  acts := β
  present := ψ
  incl := (overMap_exists a b r).choose
  source := b
  restricts := r
  agrees := (overMap_exists a b r).choose_spec.1

variable (A : Layer a)

theorem action : TowerAction α A.acts A.proj A.incl :=
  towerAction a A.source A.restricts A.agrees

def read (x : α.Place) : A.acts.Place := (place_below A.source A.action x).choose

theorem lies (x : α.Place) : LiesOver A.incl x (A.read x) :=
  (place_below A.source A.action x).choose_spec.1

theorem onto : Function.Surjective A.read := by
  intro y
  obtain ⟨x,l⟩ := place_above a A.action y
  exact ⟨x,(A.lies x).unique l⟩

theorem moves (z : Z) (x : α.Place) : A.read (z • x) = A.proj z • A.read x :=
  (A.lies _).unique ((A.lies x).smul A.action z)

def ker : Subgroup Z := A.proj.hom.toMonoidHom.ker

omit [Integers.Large Λ] in
theorem compact : IsCompact (A.ker : Set Z) :=
  isCompact_iff_compactSpace.mpr (restriction_kernel_compact _)

theorem fibre {x x' : α.Place} :
    A.read x = A.read x' ↔ ∃ z ∈ A.ker, z • x = x' := by
  constructor
  · intro h
    exact same_fibre A.action (A.lies x) (h.symm ▸ A.lies x')
  · rintro ⟨z,h,rfl⟩
    change A.proj z = 1 at h
    rw [A.moves,h,one_smul]

theorem closed_move (x : α.Place) (y : A.acts.Place) :
    IsClosed {z : Z | A.read (z • x) = y} := by
  by_cases h : ∃ z : Z, A.read (z • x) = y
  · obtain ⟨u,rfl⟩ := h
    have eq : {z : Z | A.read (z • x) = A.read (u • x)} =
        (fun z => (A.proj u)⁻¹ * A.proj z) ⁻¹' (A.read x).D := by
      ext z
      simp only [mem_ofPred_eq,mem_preimage,SetLike.mem_coe,A.moves,geometric_stabilizer,
        mul_smul,inv_smul_eq_iff]
    rw [eq]
    exact (Cocompact.closed (D := (A.read x).D)).preimage
      (continuous_const.mul A.proj.hom.continuous)
  · rw [Set.eq_empty_of_forall_notMem (show ∀ z : Z, z ∉ {z : Z | A.read (z • x) = y} from
      fun z m => h ⟨z,m⟩)]
    exact isClosed_empty

variable {A} {B : Layer a}

omit [Integers.Large Λ] in
theorem ker_mono (h : A.lower.field ≤ B.lower.field) : B.ker ≤ A.ker := by
  intro z m
  change B.proj z = 1 at m
  change A.proj z = 1
  apply eq_of_act A.lower
  · rw [A.proj.pos_hom,← B.proj.pos_hom,m]
    simp
  intro ι _ X w
  rw [A.restricts.act w,A.lower.act.one_apply w]
  exact (B.restricts.mem.mp (h w)).2 z m

omit [Integers.Large Λ] in
theorem field_mono (h : B.ker ≤ A.ker) : A.lower.field ≤ B.lower.field := by
  intro ι _ X w
  obtain ⟨n,k⟩ := A.restricts.mem.mp w
  exact B.restricts.mem.mpr ⟨n,fun z m => k z (h m)⟩

theorem reads_mono {x x' : α.Place} (h : A.lower.field ≤ B.lower.field)
    (e : B.read x = B.read x') : A.read x = A.read x' := by
  obtain ⟨z,m,k⟩ := B.fibre.mp e
  exact A.fibre.mpr ⟨z,ker_mono h m,k⟩

end Layer

end ReturnComparison.Gaussian
