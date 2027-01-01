import Gaussian.GroupLimit

/-! Compatibility of one ambient isomorphism with every geometric
stabilizer and every real break at once. -/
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

variable {a : φ.PresentsCover N α} {I : Type*} (J : I → Layer a)

def PeriodicAt (x : α.Place) (g : groupLimit J) : Prop :=
  ∀ i, g.val i ∈ ((J i).read x).D

def RamifiedAt (x : α.Place) (s : ℝ) (g : groupLimit J) : Prop :=
  ∀ i (C : ((J i).read x).Completion), g.val i ∈ geoRam C s

theorem limit_periods [Nonempty I] (d : DirectedFields J) (x : α.Place)
    (g : groupLimit J) :
    PeriodicAt J x g ↔ ∃ z ∈ x.D, groupProfile J z = g := by
  constructor
  · intro h
    refine lift_closed J d (Cocompact.closed (D := x.D)) g fun i => ?_
    exact (((J i).lies x).periods (J i).action).ge (h i)
  · rintro ⟨z,m,rfl⟩ i
    exact (((J i).lies x).periods (J i).action).le ⟨z,m,rfl⟩

theorem limit_ram [Nonempty I] (d : DirectedFields J) (n : x.IsOver p) (B : x.Completion)
    (s : ℝ) (g : groupLimit J) :
    RamifiedAt J x s g ↔ ∃ z ∈ geoRam B s, groupProfile J z = g := by
  constructor
  · intro h
    refine lift_closed J d (geoRam_compact B n s).isClosed g fun i => ?_
    let C := (presents_completions (J i).source ((J i).read x)).some
    exact (layer_ram (J i) n C B s).ge (h i C)
  · rintro ⟨z,m,rfl⟩ i C
    exact (layer_ram (J i) n C B s).le ⟨z,m,rfl⟩

theorem lie_filtered (a : φ.PresentsCover N α) :
    ∃! e : Z ≃ₜ* groupLimit (lieSystem a),
      (∀ z, e z = groupProfile (lieSystem a) z) ∧
      (∀ (x : α.Place) z, PeriodicAt (lieSystem a) x (e z) ↔ z ∈ x.D) ∧
      ∀ (p : Nat.Primes) (x : α.Place), x.IsOver p → ∀ (B : x.Completion) s z,
        RamifiedAt (lieSystem a) x s (e z) ↔ z ∈ geoRam B s := by
  have : Nonempty (LieIndex a) := (small_lie a univ_mem).nonempty
  obtain ⟨e,h,u⟩ := lie_isomorphism a
  refine ⟨e,⟨h,fun x z => ?_,fun p x n B s z => ?_⟩,fun f l => u f l.1⟩
  · simp only [limit_periods _ (lie_directed a),← h,e.injective.eq_iff,exists_eq_right]
  · simp only [limit_ram _ (lie_directed a) n B,← h,e.injective.eq_iff,exists_eq_right]

theorem finite_filtered [Motives.HasReadings Λ] (a : φ.PresentsCover N α)
    (h : CoversGal N γ) :
    ∃! e : Flow.prod GalQ ≃ₜ* groupLimit (finiteSystem a),
      (∀ z, e (coverQuotient h z) = groupProfile (finiteSystem a) z) ∧
      (∀ (x : α.Place) z, PeriodicAt (finiteSystem a) x (e z) ↔
        z ∈ x.D.map (coverQuotient h).hom.toMonoidHom) ∧
      ∀ (p : Nat.Primes) [Fact (p : ℕ).Prime] (x : α.Place), x.IsOver p →
        ∀ (v : AlgebraicPrime), Carries γ x.D p v → ∀ r g,
          RamifiedAt (finiteSystem a) x (r+1) (e (Flow.inr GalQ g)) ↔
            g ∈ upperGroup p v r := by
  have := finite_nonempty a
  obtain ⟨e,t,u⟩ := finite_isomorphism a h
  refine ⟨e,⟨t,fun x z => ?_,fun p _ x n v m r g => ?_⟩,fun f l => u f l.1⟩
  · simp only [limit_periods _ (finite_directed a),← t,e.injective.eq_iff]
    rfl
  · let B := (presents_completions a x).some
    rw [← intrinsic_upper a h n B m r,limit_ram _ (finite_directed a) n B]
    simp only [← t,e.injective.eq_iff,Subgroup.mem_map]
    refine exists_congr fun z => and_congr_right fun b => ?_
    exact ⟨fun k => (congrArg (Flow.snd GalQ) k).trans (Flow.snd_inr _),
      fun l => Flow.prod_ext (((coverQuotient h).pos_hom z).trans
        ((geoRam_mem b).2.trans (Flow.pos_inr _).symm)) (l.trans (Flow.snd_inr _).symm)⟩

end Layer

end ReturnComparison.Gaussian
