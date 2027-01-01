import Gaussian.PointedTables

/-! Injectivity for every open subgroup using the actual geometric
Frobenius theorem, including non-normal subgroups. -/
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

variable {n m : ℕ} {b : Branch}

variable [Integers.Large Λ] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

theorem branch_dense (a : φ.PresentsCover N α) (h : CoversGal N γ)
    (oH : IsOpen (H : Set GalQ)) (ρ : above γ H →ₜ* G)
    {C : Set G} (cl : IsClosed C)
    (k : ∀ᶠ p : Nat.Primes in cofinite, ∀ b : Branch, b.p = p → AtOne H b →
      ∀ u : above γ H, Marked α γ b u → ρ u ∈ C) : ∀ u, ρ u ∈ C := by
  have j : ∀ᶠ p : Nat.Primes in cofinite, ∀ u : above γ H,
      IsFrobenius N p u → ρ u ∈ C := by
    filter_upwards [k,degree_test a h oH] with p f d u m
    obtain ⟨b,e,r⟩ := frobenius_marked a h m
    exact f _ e ((d _ e _ r).mp u.property) u r
  intro z
  by_contra n
  obtain ⟨U,c,V,d,sub⟩ := mem_nhds_prod_iff.mp
    (continuous_mul.tendsto' (ρ z, 1) _ (mul_one _) (cl.isOpen_compl.mem_nhds n))
  let r : above γ H := ⟨_,RayClassTheory.real_mem (above_open γ oH) 1⟩
  obtain ⟨i,w,y,m,t⟩ := ((mapClusterPt_one_atTop_pow (ρ r)).frequently d).and_eventually
    (dense_in_subgroup (above_open γ oH) j (ρ.continuous.tendsto z c)) |>.exists
  exact sub (a := (ρ y,ρ r ^ i)) ⟨m,w⟩ (by simpa only [r,map_mul,map_pow] using t)

attribute [local instance] unitary_compact

theorem observe_injective (a : φ.PresentsCover N α) (h : CoversGal N γ)
    (oH : IsOpen (H : Set GalQ)) : Function.Injective (observe α γ H) := by
  intro χ ψ e
  have f := readout_eq (H := H) (f := fun b => χ.val (input α γ H b))
    (g := fun b => ψ.val (input α γ H b)) |>.mp e
  have r := all_inputs a h oH χ
  have s := all_inputs a h oH ψ
  obtain ⟨n,ρ,rfl⟩ := exists_rep χ
  obtain ⟨m,σ,rfl⟩ := exists_rep ψ
  apply Subtype.ext
  apply funext
  apply branch_dense a h oH (ρ.prod σ)
    (isClosed_eq ((tr_continuous (n := n)).comp continuous_fst)
      ((tr_continuous (n := m)).comp continuous_snd))
  filter_upwards [f,r,s] with p d r' s' b k l u t
  exact (r' _ k l u t).trans ((d _ k l).trans (s' _ k l u t).symm)

end Spectrum

end ReturnComparison.Gaussian
