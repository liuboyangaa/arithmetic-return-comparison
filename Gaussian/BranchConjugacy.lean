import Gaussian.OpenReturns

/-! Different geometric lifts of one algebraic prime are already in
one orbit for the preimage of any open Galois subgroup. No degree
assumption and no normality are used. -/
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

variable {Λ : Lin} [World Λ] {Θ : Theta Λ} {N : Cover Θ Z}
  {φ : OpsIn L Λ}
  {Y : Flow} {K : Type} [CField K] {β : Translations K Y} {ψ : OpsIn K Λ}
  {M : Cover Θ Y} {q : Onto Z Y} {i : K →ₒ L}

variable {x : α.Place} {y : β.Place} {spot : Spot}

variable {A : y.Completion} {B : x.Completion}

open GaussianFoundations.Places
variable {Ω : Lin} [World Ω] [Sheaves Ω] [Places Ω]
  {R : Realisation N Ω} {u : Ω.Place} {E' : Type} [OpField E']

open LanglandsGroupTheory
open Maass.Legs (CoverPoint)
namespace Spectrum
open MulAction
variable {z z' : Z} {H J : Subgroup GalQ} {T : Subgroup Z}

variable [Integers.Large Λ] {G : Type} [Group G] [TopologicalSpace G]

theorem over_same_branch (a : φ.PresentsCover N α) (h : CoversGal N γ)
    (oH : IsOpen (H : Set GalQ)) {x y : α.Place} (u : x.IsOver p) (w : y.IsOver p)
    (m : Carries γ x.D p v) (n : Carries γ y.D p v) :
    ∃ g : above γ H, (g.val : Z) • x = y := by
  obtain ⟨g,rfl⟩ := (all_points a h p).2.2.1 _ _ u w
  have e := marks_move m n
  have k : (γ g)⁻¹ ∈ closure (γ '' (x.D : Set Z)) := by
    rw [dense_image m]
    exact (stabilizer GalQ v).inv_mem e.symm
  have op := oH.preimage (continuous_const.mul continuous_id : Continuous (fun y => γ g * y))
  obtain ⟨_,l,t,d,rfl⟩ := mem_closure_iff.mp k _ op (by simp)
  exact ⟨⟨g*t,show γ (g*t) ∈ H by rw [map_mul]; exact l⟩,
    (mul_smul g t x).trans (congrArg (g • ·) (geometric_stabilizer.mp d))⟩

theorem conjugate_branch (a : φ.PresentsCover N α) (h : CoversGal N γ)
    (oH : IsOpen (H : Set GalQ)) (π : Z →ₜ* G)
    (lie : GaussianFoundations.Galois.NoSmallSubgroups G) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ b : Branch, b.p = p → ∀ z z',
      Marked α γ b z → Marked α γ b z' →
        ∃ g : above γ H, π z' = π (g.val * z * g.val⁻¹) := by
  filter_upwards [kills_inertias a h π lie] with p k b e z z' s t
  subst p
  obtain ⟨i,x,u,m,f⟩ := s
  obtain ⟨j,y,w,n,r⟩ := t
  obtain ⟨g,rfl⟩ := over_same_branch a h oH u w m n
  have b' := x.mem_D_smul.mp r
  have l := k x u _ (mul_mem b' (inv_mem f)) (by simp [i,j])
  have d : π (g.val⁻¹ * z' * g.val) = π z := mul_inv_eq_one.mp (by simpa using l)
  exact ⟨g,by simpa [map_mul,mul_assoc] using congrArg (fun x => π g.val * x * (π g.val)⁻¹) d⟩

theorem same_branch (a : φ.PresentsCover N α) (h : CoversGal N γ)
    (oH : IsOpen (H : Set GalQ)) (ρ : above γ H →ₜ* G)
    (lie : GaussianFoundations.Galois.NoSmallSubgroups G) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ b : Branch, b.p = p → ∀ z z',
      Marked α γ b z → Marked α γ b z' → ∃ g : above γ H,
        ∀ n : ℕ, ∀ m : z^n ∈ above γ H, ∃ m' : z'^n ∈ above γ H,
          ρ ⟨z'^n,m'⟩ = ρ (g * ⟨z^n,m⟩ * g⁻¹) := by
  obtain ⟨Y,π,l,k,_⟩ := exists_through (above_open γ oH) ρ ρ lie lie
  filter_upwards [conjugate_branch a h oH π l] with p d b e z z' m m'
  obtain ⟨g,r⟩ := d _ e z z' m m'
  refine ⟨g,fun n t => k (g * ⟨z^n,t⟩ * g⁻¹) (z'^n) ?_⟩
  show π (g.val * z^n * g.val⁻¹) = π (z'^n)
  rw [map_pow,r,← map_pow,conj_pow]

end Spectrum

end ReturnComparison.Gaussian
