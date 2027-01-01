import Gaussian.WeilPlace

/-! Intrinsic upper numbering. The source parameter is r + 1, so
the interval -1 < r ≤ 0 carries the whole inertia subgroup. -/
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

open QuaternionForms.Weil QuaternionForms.Weil.Numbers
variable [Fact (p : ℕ).Prime] {ι : Qbar →ₐ[ℚ] PadicAlgCl p}

def padicRam (ι : Qbar →ₐ[ℚ] PadicAlgCl p) (r : ℝ) : Subgroup GalQ :=
  (WeilGroup.ramificationGroup p (r + 1)).map (res ι)

theorem padicRam_compact (ι : Qbar →ₐ[ℚ] PadicAlgCl p) (r : ℝ) :
    IsCompact (padicRam ι r : Set GalQ) :=
  ((QuaternionForms.Local.isFiltration_ram p).compact (r+1)).image (continuous_res ι)

theorem padicRam_normal {g : GalQ} (h : g • padicMark ι = padicMark ι)
    (r : ℝ) {z : GalQ} (a : z ∈ padicRam ι r) : g*z*g⁻¹ ∈ padicRam ι r := by
  have b : g ∈ (PadicAbsoluteGaloisGroup.restrict ι).range := by
    apply QuaternionForms.Weil.Numbers.mem_range
    intro x n
    rw [← padic_abs,fixed_abs h,padic_abs]
    exact n
  obtain ⟨σ,rfl⟩ := b
  obtain ⟨w,k,rfl⟩ := a
  let f (τ : PadicAbsoluteGaloisGroup p) := PadicAbsoluteGaloisGroup.restrict ι τ *
    res ι w * (PadicAbsoluteGaloisGroup.restrict ι τ)⁻¹
  have c : Continuous f := by
    have := continuous_restrict ι
    unfold f
    fun_prop
  exact QuaternionForms.Local.denseRange_gal.induction_on σ
    ((padicRam_compact ι r).isClosed.preimage c) fun u =>
      ⟨u*w*u⁻¹,(QuaternionForms.Local.normal_ram _).conj_mem _ k u,
        by rw [map_mul,map_mul,map_inv]; rfl⟩

theorem padicMark_comp (ι : Qbar →ₐ[ℚ] PadicAlgCl p) (g : GalQ) :
    padicMark (ι.comp g) = g⁻¹ • padicMark ι := by
  refine AlgebraicPrime.ext ?_ ?_
  · rfl
  ext z
  rw [padic_abs, AlgebraicPrime.smul_abs,padic_abs]
  rfl

theorem upper_embedding {τ : Qbar →ₐ[ℚ] PadicAlgCl p}
    (h : padicMark ι = padicMark τ) (r : ℝ) : padicRam ι r = padicRam τ r := by
  obtain ⟨g,b⟩ := exists_gal_comp ι.toRingHom τ.toRingHom
  obtain rfl : τ = ι.comp g := AlgHom.ext fun x => (b x).symm
  rw [padicMark_comp] at h
  refine le_antisymm ?_ ?_
  · intro z hz
    obtain ⟨w,k,e⟩ := padicRam_normal ((inv_smul_eq_iff.mp h.symm).symm) r hz
    refine ⟨w,k,?_⟩
    change PadicAbsoluteGaloisGroup.restrict (ι.comp g) (WeilGroup.gal w) = z
    rw [restrict_comp]
    change g⁻¹ * res ι w * g = z
    rw [e]
    group
  · rintro _ ⟨w,k,rfl⟩
    have t := padicRam_normal h.symm r (z := res ι w) ⟨w,k,rfl⟩
    change PadicAbsoluteGaloisGroup.restrict (ι.comp g) (WeilGroup.gal w) ∈ _
    rw [restrict_comp]
    rwa [inv_inv] at t

def upperGroup (p : Nat.Primes) [Fact (p : ℕ).Prime] (v : AlgebraicPrime) (r : ℝ) :
    Subgroup GalQ :=
  ⨅ (ι : Qbar →ₐ[ℚ] PadicAlgCl p) (_ : padicMark ι = v), padicRam ι r

theorem upper_eq (e : padicMark ι = v) (r : ℝ) :
    upperGroup p v r = padicRam ι r := by
  refine le_antisymm ((iInf_le _ ι).trans (iInf_le _ e)) (le_iInf fun τ => le_iInf fun h => ?_)
  exact (upper_embedding (e.trans h.symm) r).le

end ReturnComparison.Gaussian
