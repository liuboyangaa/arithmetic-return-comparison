import Gaussian.LieSystem

/-! The exact limit of the finite geometric point spaces is the point
space of the arithmetic quotient. Every larger source has precisely
the indicated residual orbits; all Lie quotients recover the source. -/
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
variable [HasReadings Λ] {B : Layer a}

def Family {ι : Type*} (A : ι → Layer a) :=
  {y : ∀ i, (A i).acts.Place // Coherent A y}

def record {ι : Type*} (A : ι → Layer a) (x : α.Place) : Family A :=
  ⟨_,coherent_read A x⟩

omit [HasReadings Λ] in
theorem lie_bijective (a : φ.PresentsCover N α) :
    Function.Bijective (record (lieSystem a)) := by
  constructor
  · intro x y e
    refine (lie_reconstruction a _ (coherent_read _ y)).unique ?_ (fun i => rfl)
    exact congrFun (congrArg Subtype.val e)
  · rintro ⟨y,k⟩
    obtain ⟨x,h,_⟩ := lie_reconstruction a y k
    exact ⟨x,Subtype.ext (funext h)⟩

theorem finite_fibres (h : CoversGal N γ) (a : φ.PresentsCover N α) (x y : α.Place) :
    record (finiteSystem a) x = record (finiteSystem a) y ↔
      ∃ z : Z, Z.pos z = 0 ∧ γ z = 1 ∧ z • x = y := by
  have := finite_nonempty a
  unfold record Family
  rw [Subtype.ext_iff,funext_iff]
  change (∀ i, (finiteSystem a i).read x = (finiteSystem a i).read y) ↔ _
  rw [limit_fibre _ (finite_directed a)]
  simp only [finite_residual a h,and_assoc]

theorem finite_bijective (h : CoversGal N γ) (a : φ.PresentsCover N α)
    (zero : ∀ z : Z, Z.pos z = 0 → γ z = 1 → z = 1) :
    Function.Bijective (record (finiteSystem a)) := by
  have := finite_nonempty a
  constructor
  · intro x y e
    obtain ⟨z,t,g,rfl⟩ := (finite_fibres h a x y).mp e
    rw [zero z t g,one_smul]
  · rintro ⟨y,k⟩
    obtain ⟨x,u⟩ := lift_places _ (finite_directed a) y k
    exact ⟨x,Subtype.ext (funext u)⟩

theorem finite_limit (h : CoversGal N γ)
    (k : ∀ z : Z, z ∈ B.ker ↔ Z.pos z = 0 ∧ γ z = 1) :
    ∃ e : B.acts.Place ≃ Family (finiteSystem a),
      ∀ x : α.Place, e (B.read x) = record (finiteSystem a) x := by
  have := finite_nonempty a
  have eq (x y : α.Place) : B.read x = B.read y ↔
      record (finiteSystem a) x = record (finiteSystem a) y := by
    rw [B.fibre,finite_fibres h]
    simp only [k,and_assoc]
  let f (y : B.acts.Place) := record (finiteSystem a) (B.onto y).choose
  have hit (x : α.Place) : f (B.read x) = record (finiteSystem a) x :=
    (eq _ _).mp (B.onto _).choose_spec
  have inj : Function.Injective f := by
    intro x y
    obtain ⟨u,rfl⟩ := B.onto x
    obtain ⟨v,rfl⟩ := B.onto y
    rw [hit,hit,eq]
    exact id
  have sur : Function.Surjective f := by
    rintro ⟨y,m⟩
    obtain ⟨x,u⟩ := lift_places _ (finite_directed a) y m
    exact ⟨B.read x,(hit x).trans (Subtype.ext (funext u))⟩
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩,hit⟩

theorem arithmetic_limit (h : CoversGal N γ) (a : φ.PresentsCover N α)
    {T : Cover Θ (.prod GalQ)} {δ : Translations K (Flow.prod GalQ)}
    (b : ψ.PresentsCover T δ) (r : Restricts N T (coverQuotient h)) :
    ∃ e : δ.Place ≃ Family (finiteSystem a), ∀ x : α.Place,
      e ((ofRestriction a b r).read x) = record (finiteSystem a) x := by
  refine finite_limit (B := ofRestriction a b r) h fun z => ?_
  change coverQuotient h z = 1 ↔ _
  exact ⟨fun u => ⟨((coverQuotient h).pos_hom z).symm.trans (by rw [u]; simp),
      (congrArg (Flow.snd GalQ) u).trans (map_one _)⟩,
    fun e => Flow.prod_ext (e.1.trans (by simp)) (e.2.trans (map_one _).symm)⟩

end Layer

end ReturnComparison.Gaussian
