import Gaussian.RowSpecial

/-! The reconstructed arithmetic mark of the actual crossing row is
the equivariant mark of its canonical geometric specialization. -/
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

open GaussianFoundations.Places
variable {Ω : Lin} [World Ω] [Sheaves Ω] [Places Ω]
  {R : Realisation N Ω} {u : Ω.Place} {E' : Type} [OpField E']

theorem row_tag {c : GaussianFoundations.Curve Ω Z} (r : Realizes γ c u p v) :
    ∃ z ∈ c.stab u, γ z ≠ 1 := by
  obtain ⟨_,hp,k,_⟩ := r
  have a := frob_slice hp 1
  have l := a
  rw [← k] at l
  obtain ⟨z,m,_,e⟩ := (read_place _ _).mp l
  exact ⟨z,m,e.symm ▸ positive_ne_one hp one_pos a⟩

theorem row_detects {c : GaussianFoundations.Curve Ω Z} (r : Realizes γ c u p v)
    {w : AlgebraicPrime} (h : ∀ z ∈ c.stab u, γ z • w = w) : v = w := by
  obtain ⟨z,m,n⟩ := row_tag r
  exact fixed_unique n (carries_fixed (show Carries γ (c.stab u) p v from r) m) (h z m)

theorem evaluation_mark (a : φ.PresentsCover N α) (h : CoversGal N γ)
    (e : Evaluates φ R u o) (r : Realizes γ R.curve u p v) :
    o.IsOver p ∧ Carries γ o.D p v := by
  obtain ⟨_,_,_,A,d⟩ := presentation_data a h
  have sub := evaluates_periods a e
  obtain ⟨_|t,b⟩ := A.exists_spot o
  · obtain ⟨w,k,_⟩ := infinity_place A d b
    have f := row_detects r fun _ m => arch_fixed k (sub m)
    obtain ⟨_,s,_⟩ := k
    exact ((r.2.choose.ne_zero) (f.symm ▸ s.1)).elim
  · obtain ⟨w,k,_⟩ := geometric_returns A d (cover_onto h) b
    obtain rfl := row_detects r fun _ m => carries_fixed k (sub m)
    obtain rfl : p = t := Subtype.ext (r.1.symm.trans k.1)
    exact ⟨b,k⟩

def IsEvaluation (φ : OpsIn L Λ) (R : Realisation N Ω) (u : Ω.Place)
    (p : Nat.Primes) (γ : Z →ₜ* GalQ) (o : α.Place) : Prop :=
  Evaluates φ R u o ∧ o.IsOver p ∧ R.curve.stab u ≤ o.D ∧
  (R.curve.stab u).map (motion γ) = o.D.map (motion γ) ∧
  ∀ v, Realizes γ R.curve u p v ↔ Carries γ o.D p v

theorem is_evaluation (a : φ.PresentsCover N α) (h : CoversGal N γ)
    (r : Realizes γ R.curve u p v) :
    ∃! o : α.Place, IsEvaluation φ R u p γ o := by
  obtain ⟨z,m,d⟩ := row_tag r
  have nt : R.curve.stab u ≠ ⊥ := by
    intro f
    rw [f,Subgroup.mem_bot] at m
    exact d (by rw [m,map_one])
  obtain ⟨o,e,t⟩ := periodic_evaluation a R nt
  obtain ⟨b,k⟩ := evaluation_mark a h e r
  refine ⟨o,⟨e,b,evaluates_periods a e,?_,?_⟩,fun _ l => t _ l.1⟩
  · exact r.2.choose_spec.2.trans k.2.choose_spec.2.symm
  · exact fun _ => ⟨fun l => (realizes_unique l r).symm ▸ k,
      fun l => (carries_unique l k).symm ▸ r⟩

theorem ae_evaluation (a : φ.PresentsCover N α) (h : CoversGal N γ)
    (R : Realisation N Ω) (p : Nat.Primes) :
    ∀ᵐ u ∂curveLaw R.curve p, ∃! o : α.Place, IsEvaluation φ R u p γ o := by
  filter_upwards [gaussian_return (matches_of_cover R h) p] with u ⟨_,r,_⟩
  exact is_evaluation a h r

end ReturnComparison.Gaussian
