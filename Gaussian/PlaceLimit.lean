import Gaussian.Transitions

/-! Every coherent family of actual periodic places has a simultaneous
lift. No countability is required of the diagram, only directedness.
The ambiguity is one orbit of the common kernel. -/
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
variable {ι : Type*} (A : ι → Layer a)

def Coherent (y : ∀ i, (A i).acts.Place) : Prop :=
  ∀ i j (h : (A i).lower.field ≤ (A j).lower.field), drop h (y j) = y i

def DirectedFields : Prop := Directed (· ≤ ·) fun i => (A i).lower.field

theorem coherent_read (x : α.Place) : Coherent A (fun i => (A i).read x) :=
  fun _ _ h => drop_read h x

variable [Nonempty ι]

theorem lift_places (d : DirectedFields A) (y : ∀ i, (A i).acts.Place) (k : Coherent A y) :
    ∃ x : α.Place, ∀ i, (A i).read x = y i := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨x,e⟩ := (A i₀).onto (y i₀)
  let W (i : ι) := {z : Z | (A i).read (z • x) = y i}
  have cl i : IsClosed (W i) := (A i).closed_move x _
  have finite (F : Finset ι) : ((A i₀).ker ∩ ⋂ i ∈ F, W i : Set Z).Nonempty := by
    obtain ⟨j,h⟩ := Directed.finset_le d (insert i₀ F)
    obtain ⟨w,u⟩ := (A j).onto (y j)
    have eq (i : ι) (m : i ∈ insert i₀ F) : (A i).read w = y i := by
      rw [← drop_read (h i m) w,u,k i j]
    obtain ⟨z,f,rfl⟩ := (A i₀).fibre.mp
      (e.trans (eq i₀ (Finset.mem_insert_self _ _)).symm)
    exact ⟨z,f,mem_iInter₂.mpr fun i m => eq i (Finset.mem_insert_of_mem m)⟩
  obtain ⟨z,_,t⟩ := (A i₀).compact.inter_iInter_nonempty W cl finite
  exact ⟨z • x,mem_iInter.mp t⟩

theorem limit_fibre (d : DirectedFields A) (x x' : α.Place) :
    (∀ i, (A i).read x = (A i).read x') ↔
      ∃ z ∈ ⨅ i, (A i).ker, z • x = x' := by
  classical
  constructor
  · intro all
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    let W (i : ι) : Set Z := {z | z ∈ (A i).ker ∧ z • x = x'}
    obtain ⟨u,_,rfl⟩ := (A i₀).fibre.mp (all i₀)
    have cl (i) : IsClosed (W i) := by
      have eq : {z : Z | z • x = u • x} = (fun z => u⁻¹*z) ⁻¹' x.D := by
        ext z
        simp only [mem_ofPred_eq,mem_preimage,SetLike.mem_coe,geometric_stabilizer,
          mul_smul,inv_smul_eq_iff]
      apply (A i).compact.isClosed.inter (show IsClosed {z : Z | z • x = u • x} from ?_)
      rw [eq]
      exact (Cocompact.closed (D := x.D)).preimage (continuous_const_mul _)
    have finite (F : Finset ι) : ((A i₀).ker ∩ ⋂ i ∈ F, W i : Set Z).Nonempty := by
      obtain ⟨j,h⟩ := Directed.finset_le d (insert i₀ F)
      obtain ⟨z,f,r⟩ := (A j).fibre.mp (all j)
      exact ⟨z,ker_mono (h i₀ (Finset.mem_insert_self _ _)) f,
        mem_iInter₂.mpr fun i m => ⟨ker_mono (h i (Finset.mem_insert_of_mem m)) f,r⟩⟩
    obtain ⟨z,_,t⟩ := (A i₀).compact.inter_iInter_nonempty W cl finite
    exact ⟨z,Subgroup.mem_iInf.mpr fun i => (mem_iInter.mp t i).1,(mem_iInter.mp t i₀).2⟩
  · rintro ⟨z,h,e⟩ i
    exact (A i).fibre.mpr ⟨z,Subgroup.mem_iInf.mp h i,e⟩

theorem unique_lift (d : DirectedFields A) (sep : (⨅ i, (A i).ker) = ⊥)
    (y : ∀ i, (A i).acts.Place) (k : Coherent A y) :
    ∃! x : α.Place, ∀ i, (A i).read x = y i := by
  obtain ⟨x,e⟩ := lift_places A d y k
  refine ⟨x,e,fun w h => ?_⟩
  obtain ⟨z,m,rfl⟩ := (limit_fibre A d x w).mp fun i => (e i).trans (h i).symm
  rw [show z = 1 from sep.le m,one_smul]

end Layer

end ReturnComparison.Gaussian
