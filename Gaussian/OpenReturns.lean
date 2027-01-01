import Gaussian.Branches

/-! For every fixed no-small-subgroups target, all geometric inertias
above sufficiently large primes vanish in that target. The exceptional
set of primes may depend on the target. -/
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

theorem kills_inertias (a : φ.PresentsCover N α) (h : CoversGal N γ)
    (π : Z →ₜ* G) (lie : GaussianFoundations.Galois.NoSmallSubgroups G) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ x : α.Place, x.IsOver p →
      ∀ u ∈ x.D, Z.pos u = 0 → π u = 1 := by
  filter_upwards [LanglandsGroupTheory.eventually_unramified N π lie] with p k x m u n t
  obtain ⟨_,_,Δ,_,P,_,l⟩ := exists_frobenius N p
  obtain ⟨y,b,r⟩ := period_place a P l
  obtain ⟨g,rfl⟩ := (all_points a h p).2.2.1 _ _ b m
  have e := k P l _ (r.ge (y.mem_D_smul.mp n)) (by simp [t])
  simpa [map_mul,mul_assoc] using congrArg (fun q => π g * q * (π g)⁻¹) e

theorem large_powers (a : φ.PresentsCover N α) (h : CoversGal N γ)
    (π : Z →ₜ* G) (lie : GaussianFoundations.Galois.NoSmallSubgroups G) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ x : α.Place, x.IsOver p →
      ∀ z ∈ x.D, Z.pos z = Real.log p → ∀ u ∈ x.D, ∃ n : ℤ, π u = π (z^n) := by
  filter_upwards [kills_inertias a h π lie] with p k x m z f t u l
  obtain ⟨n,e⟩ := m.le (Set.mem_range.mpr ⟨(⟨u,l⟩ : x.D),rfl⟩)
  change (n : ℤ) • Real.log p = Z.pos u at e
  have eq := k x m _ (mul_mem l (inv_mem (x.D.zpow_mem f n)))
    (by simp [t,← e])
  exact ⟨n,mul_inv_eq_one.mp (by simpa using eq)⟩

theorem degree_test (a : φ.PresentsCover N α) (h : CoversGal N γ)
    (oH : IsOpen (H : Set GalQ)) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ b : Branch, b.p = p →
      ∀ z, Marked α γ b z → (z ∈ above γ H ↔ AtOne H b) := by
  obtain ⟨Y,q,lie,s⟩ := exists_lie_hom ((above_open γ oH).mem_nhds (one_mem _))
  filter_upwards [large_powers a h q.1 lie] with p k b e z m
  refine ⟨fun w => ?_,m.mem⟩
  obtain ⟨t,x,f,r,n⟩ := m
  change (stabilizer GalQ b.v : Set GalQ) ⊆ _
  rw [← dense_image r]
  apply closure_minimal _ (H.isClosed_of_isOpen oH)
  rintro _ ⟨u,d,rfl⟩
  obtain ⟨j,bj⟩ := k x (e ▸ f) z n (t.trans (by rw [e])) u d
  have eq : q.1 (u * (z^j)⁻¹) = 1 := by rw [map_mul,bj,map_inv,mul_inv_cancel]
  have g : u * (z^j)⁻¹ ∈ above γ H := s _ eq
  exact show u ∈ above γ H from by simpa using mul_mem g ((above γ H).zpow_mem w j)

end Spectrum

end ReturnComparison.Gaussian
