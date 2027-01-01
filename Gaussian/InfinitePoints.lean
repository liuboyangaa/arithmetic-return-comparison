import Gaussian.ArchExistence
import Gaussian.NaturalReturns

/-! The infinite point and its marking are forced by the original
Gaussian presentation, including over an arbitrary Base. -/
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

open MulAction
variable {w : AlgebraicPrime} {H : Subgroup Z}

theorem arch_fixed (h : ArchCarries γ H v) {z : Z} (m : z ∈ H) : γ z • v = v := by
  obtain ⟨c,a,k⟩ := h
  exact (a.stabilizer _).mpr ((k _ _).mp ⟨z,m,rfl,rfl⟩)

theorem arch_detects (h : ArchCarries γ H v) (k : ∀ z ∈ H, γ z • w = w) : v = w := by
  obtain ⟨c,a,l⟩ := h
  obtain ⟨z,m,_,r⟩ := (l 0 c).mpr (.inr rfl)
  exact fixed_unique a.nontrivial ((a.stabilizer _).mpr (.inr rfl)) (r ▸ k z m)

theorem arch_image (h : ArchCarries γ H v) :
    γ '' (H : Set Z) = (stabilizer GalQ v : Set GalQ) := by
  refine Subset.antisymm (image_subset_iff.mpr fun z m => arch_fixed h m) fun g m => ?_
  obtain ⟨c,a,l⟩ := h
  obtain ⟨z,k,_,e⟩ := (l 0 g).mpr ((a.stabilizer g).mp m)
  exact ⟨z,k,e⟩

theorem arch_components [Motives.HasReadings Λ] (k : CoversGal N γ)
    (m : ArchCarries γ H v) :
    ∃ E : ConnectedComponents (Z ⧸ H) ≃ₜ (GalQ ⧸ stabilizer GalQ v),
      ∀ z : Z, E (↑(↑z : Z ⧸ H)) = ↑(γ z) :=
  component_space_of_dense (by rw [arch_image m,(closed_decomposition v).closure_eq])
    (cover_onto k) (fun z => (cover_components k z).mp)

theorem infinity_place (A : Cone.Arithmetic α κ) (data : Setting E κ S γ)
    (h : o.IsOver none) : ∃! v, ArchCarries γ o.D v := by
  have := Zeros.riemann Main.riemann
  obtain ⟨D,μ,s,e,_⟩ := A.exists_splits h (A.nonempty_completion o).some
  rw [← e]
  obtain ⟨v,m⟩ := arch_exists s data
  exact ⟨v,m,fun w k => arch_detects k fun _ => arch_fixed m⟩

def InfinityMarks (α : Translations L Z) (γ : Z →ₜ* GalQ)
    (f : {o : α.Place // o.IsOver none} → AlgebraicPrime) : Prop :=
  ∀ (o : α.Place) (h : o.IsOver none) (z : Z), f ⟨z • o,h.smul z⟩ = γ z • f ⟨o,h⟩

theorem infinity_unique {f : {o : α.Place // o.IsOver none} → AlgebraicPrime}
    (k : InfinityMarks α γ f) (h : o.IsOver none) (m : ArchCarries γ o.D v) :
    v = f ⟨o,h⟩ := by
  apply arch_detects m
  intro z hz
  rw [← k o h z]
  exact congrArg f (Subtype.ext (geometric_stabilizer.mp hz))

def InfinitePoints (α : Translations L Z) (γ : Z →ₜ* GalQ) : Prop :=
  (∃ o : α.Place, o.IsOver none) ∧
  (∃! f, InfinityMarks α γ f) ∧
  ∀ f, InfinityMarks α γ f →
    (∀ x : {o : α.Place // o.IsOver none}, ArchCarries γ x.val.D (f x)) ∧
    ∀ v : AlgebraicPrime, v.p = 0 → ∃ x, f x = v

theorem infinite_points (a : φ.PresentsCover N α) (h : CoversGal N γ) :
    InfinitePoints α γ := by
  obtain ⟨_,_,_,A,d⟩ := presentation_data a h
  choose f k using fun x : {o : α.Place // o.IsOver none} =>
    (infinity_place A d x.2).exists
  refine ⟨A.exists_place none,⟨f,?_,fun g m => funext fun x =>
    (infinity_unique m x.2 (k x)).symm⟩,fun g m => ?_⟩
  · intro x b z
    apply arch_detects (k _)
    intro u l
    have e := arch_fixed (k ⟨x,b⟩) (x.mem_D_smul.mp l)
    simpa [map_mul,mul_smul] using congrArg (γ z • ·) e
  have ne (x : {o : α.Place // o.IsOver none}) : f x = g x :=
    infinity_unique m x.2 (k x)
  rw [← funext ne] at m ⊢
  refine ⟨k,fun v p => ?_⟩
  obtain ⟨x,t⟩ := A.exists_place none
  obtain ⟨_,c,_⟩ := k ⟨x,t⟩
  obtain ⟨b,e⟩ := AlgebraicPrime.exists_smul_eq (c.1.trans p.symm)
  obtain ⟨z,rfl⟩ := cover_onto h b
  exact ⟨_,(m x t z).trans e⟩

theorem all_geometric_points (B : AbelianMotives.Base) :
    ∃ (K : Type) (_ : CField K) (β : Translations K B.Z) (ψ : OpsIn K B.L₀),
      ψ.PresentsCover B.E.toCover β ∧
      (∀ p : Nat.Primes, AllPoints β B.E.galois p) ∧ InfinitePoints β B.E.galois := by
  have := B.ground.large
  obtain ⟨K,_,β,ψ,a,m⟩ := base_points B
  exact ⟨K,_,β,ψ,a,m,infinite_points a ((cover_iff B.R).mpr B.tied.isMatch)⟩

end ReturnComparison.Gaussian
