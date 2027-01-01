import Gaussian.LocalQuotient

/-! Nonvacuity, separation and normalization of the arithmetic filtration. -/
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

theorem mark_embedding (e : v.p = p) : ∃ ι : Qbar →ₐ[ℚ] PadicAlgCl p, padicMark ι = v := by
  let τ : Qbar →ₐ[ℚ] PadicAlgCl p := IsAlgClosed.lift
  obtain ⟨g,h⟩ := AlgebraicPrime.exists_smul_eq (show (padicMark τ).p = v.p from e.symm)
  exact ⟨τ.comp (g⁻¹ : GalQ),by rw [padicMark_comp,inv_inv,h]⟩

theorem upper_compact (e : v.p = p) (r : ℝ) : IsCompact (upperGroup p v r : Set GalQ) := by
  obtain ⟨τ,f⟩ := mark_embedding e
  rw [upper_eq f]
  exact padicRam_compact τ r

theorem upper_decreasing (e : v.p = p) : Antitone (upperGroup p v) := by
  obtain ⟨τ,f⟩ := mark_embedding e
  intro a b h
  rw [upper_eq f,upper_eq f]
  exact Subgroup.map_mono ((QuaternionForms.Local.isFiltration_ram p).anti
    (add_le_add_left h 1))

theorem upper_deep (e : v.p = p) : ⨅ r, upperGroup p v r = ⊥ := by
  obtain ⟨τ,f⟩ := mark_embedding e
  have inj := (restrict_injective τ).comp QuaternionForms.Local.gal_injective
  apply le_bot_iff.mp
  intro g hg
  rw [Subgroup.mem_iInf] at hg
  simp_rw [upper_eq f, padicRam] at hg
  obtain ⟨z,_,rfl⟩ := hg 0
  suffices z = 1 by simp [this]
  apply (QuaternionForms.Local.isFiltration_ram p).eq_one
  intro s
  obtain ⟨w,n,k⟩ := hg (s-1)
  rw [sub_add_cancel] at n
  exact (show w = z from inj k) ▸ n

theorem upper_inertia {w : x.D →ₜ* WeilGroup p} (k : FilteredLocal γ B v ι w)
    (m : Carries γ x.D p v) (hp : v.p.Prime) {r : ℝ} (u : r ≤ 0) :
    upperGroup p v r = localInertia hp := by
  obtain ⟨_,_,a,_⟩ := m
  rw [upper_eq k.1,padicRam,(QuaternionForms.Local.isFiltration_ram p).start
    (by simpa using u : r+1 ≤ 1),QuaternionForms.Local.Fields.ram_zero]
  ext g
  change _ ↔ g ∈ slice (localGroup v hp) 0
  rw [← a,along_iff]
  have pos (z : x.D) : Z.pos z = 0 ↔ WeilGroup.deg (w z) = 0 := by
    change pos z = 0 ↔ _
    rw [k.2.2.1,mul_eq_zero,or_iff_left p.property.log_pos.ne',Int.cast_eq_zero]
  simp only [Int.cast_zero,zero_mul]
  constructor
  · rintro ⟨y,b,rfl⟩
    obtain ⟨z,rfl⟩ := k.2.1.surjective y
    exact ⟨z,z.property,(pos z).mpr b,k.2.2.2.1 z⟩
  · rintro ⟨z,b,l,rfl⟩
    exact ⟨w ⟨z,b⟩,(pos ⟨z,b⟩).mp l,(k.2.2.2.1 _).symm⟩

end ReturnComparison.Gaussian
