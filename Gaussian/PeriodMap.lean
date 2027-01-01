import Gaussian.ArchTime
import GaussianModel.QuaternionForms.Cone.Compositum
import GaussianModel.QuaternionForms.Cover.Quotient

/-! Maps on actual stabilizers and extensions to valuation fields.
Both ambient translation groups can be nontrivial. -/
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

def periodMap (t : TowerAction α β q i) (h : LiesOver i x y) :
    ScaledHom x.D y.D where
  toFun z := ⟨q z,(h.periods t).le ⟨z,z.2,rfl⟩⟩
  map_one' := Subtype.ext (map_one q.hom)
  map_mul' z u := Subtype.ext (map_mul q.hom z.val u.val)
  continuous_toFun := (q.hom.continuous.comp continuous_subtype_val).subtype_mk _
  pos_map' z := q.pos_hom z

theorem period_onto (t : TowerAction α β q i) (h : LiesOver i x y) :
    Function.Surjective (periodMap t h) := by
  intro z
  obtain ⟨u,m,e⟩ := (h.periods t).ge z.2
  exact ⟨⟨u,m⟩,Subtype.ext e⟩

theorem period_small (π : ScaledHom x.D y.D) (V : Set x.D) (n : V ∈ 𝓝 1) :
    ∀ᶠ g : π.gal in 𝓝 1, ∀ σ : x.D, σ * g * σ⁻¹ ∈ V := by
  obtain ⟨ε,p,k⟩ := Metric.mem_nhds_iff.mp n
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨ε,p,fun g h σ => k ?_⟩
  change dist (σ.val * g.val.val * σ.val⁻¹) 1 < ε
  rw [← dist_mul_right _ _ σ.val, inv_mul_cancel_right, one_mul, ← dist_mul_left σ.val⁻¹,
    inv_mul_cancel_left, inv_mul_cancel]
  exact h

theorem valued_extension (t : TowerAction α β q i) (h : LiesOver i x y)
    (A : y.Completion) (B : x.Completion) :
    ∃ (c : ℝ) (f : A.F →ₒ B.F), Scales c f ∧ (∀ a, f (A.ι a) = B.ι (i a)) ∧
      ∀ σ a, B.S σ (f a) = f (A.S (periodMap t h σ) a) := by
  obtain ⟨c,f,d,k⟩ := A.toGerm.exists_scales (B.ι.comp i) fun a =>
    B.finite.trans (h a)
  have ext (a) : f (A.ι a) = B.ι (i a) := k a
  refine ⟨c,f,d,ext,?_⟩
  intro σ a
  have b : Scales (expo σ) (B.S σ) := ⟨expPosition_pos _,B.S.v_apply _⟩
  have r : Scales (expo (periodMap t h σ)) (A.S (periodMap t h σ)) :=
    ⟨expPosition_pos _,A.S.v_apply _⟩
  refine DFunLike.congr_fun (ValuedFieldHom.Dense.ext (E := A.toGerm.isValuation_comp.Field)
    (φ := ⟨A.ι,fun _ => rfl⟩) A.dense (b.comp d) (d.comp r) ?_) a
  intro (u : K)
  change B.S σ (f (A.ι u)) = f (A.S (periodMap t h σ) (A.ι u))
  rw [ext,B.equivariant,A.equivariant,ext,t.act]
  rfl

def HasLocalCover (i : K →ₒ L) (A : y.Completion) (B : x.Completion)
    (π : ScaledHom x.D y.D) : Prop :=
  ∃ (P : Type) (_ : VField P) (T : Scaling P x.D)
      (φ : A.F →ᵥ P) (e : L →ₒ P) (j : P →ₒ B.F) (c : ℝ),
    T.Covers A.S φ π ∧ Scales c j ∧
    (∀ a, j (e a) = B.ι a) ∧ (∀ a, e (i a) = φ (A.ι a)) ∧
    ∀ σ a, B.S σ (j a) = j (T σ a)

end ReturnComparison.Gaussian
