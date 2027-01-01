import Gaussian.FiniteLayers

/-! Keeping all Lie quotient covers recovers the original periodic
places, including those at infinity. The residual-kernel condition is
discharged by the original Gaussian approximation theorem. -/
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

abbrev LieIndex (a : φ.PresentsCover N α) := {A : Layer a // A.group.Lie}

def lieSystem (i : LieIndex a) : Layer a := i.val

theorem small_lie {U : Set Z} (k : U ∈ 𝓝 1) :
    ∃ A : LieIndex a, (A.val.ker : Set Z) ⊆ U := by
  obtain ⟨Y,q,m,j⟩ := exists_lie_hom k
  obtain ⟨M,r⟩ := exists_quotient N (Onto.ofHom q)
  obtain ⟨_,_,_,_,b⟩ := exists_presentsCover M
  exact ⟨⟨ofRestriction a b r,m⟩,fun z h => j z h⟩

omit [Integers.Large Λ] in
theorem lie_control (A : LieIndex a) :
    ∃ U ∈ 𝓝 (1 : Z), ∀ B : Subgroup Z, (B : Set Z) ⊆ U → B ≤ A.val.ker := by
  obtain ⟨V,v,t⟩ := A.2
  refine ⟨A.val.proj.hom ⁻¹' V,
    A.val.proj.hom.continuous.tendsto' _ _ (map_one A.val.proj.hom) v,fun B h z m => ?_⟩
  have l := t (B.map A.val.proj.hom.toMonoidHom) (by
    rintro _ ⟨b,p,rfl⟩
    exact h p)
  exact l.le ⟨z,m,rfl⟩

theorem lie_directed : DirectedFields (lieSystem a) := by
  intro A B
  obtain ⟨_,h,p⟩ := lie_control a A
  obtain ⟨_,k,q⟩ := lie_control a B
  obtain ⟨C,c⟩ := small_lie a (inter_mem h k)
  exact ⟨C,field_mono (p _ (c.trans inter_subset_left)),
    field_mono (q _ (c.trans inter_subset_right))⟩

theorem lie_residual : (⨅ i : LieIndex a, (lieSystem a i).ker) = ⊥ := by
  apply bot_unique
  intro z m
  change z = 1
  by_contra n
  obtain ⟨A,k⟩ := small_lie a (compl_singleton_mem_nhds (Ne.symm n))
  exact k (Subgroup.mem_iInf.mp m A) rfl

theorem lie_reconstruction (y : ∀ i, (lieSystem a i).acts.Place)
    (k : Coherent (lieSystem a) y) :
    ∃! x : α.Place, ∀ i, (lieSystem a i).read x = y i := by
  have : Nonempty (LieIndex a) := (small_lie a univ_mem).nonempty
  exact unique_lift _ (lie_directed a) (lie_residual a) y k

end Layer

end ReturnComparison.Gaussian
