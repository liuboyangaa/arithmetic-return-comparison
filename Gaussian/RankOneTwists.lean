import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Steps
import Gaussian.OneSuffices

/-! Rank-one weights used to separate a single returning sheet. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GeneralLinearForms.Unique GaussianFoundations Function Set Filter Topology
open LocalLanglandsTheory
open scoped Classical
namespace Twisted
variable {Z Γ : Type} [Group Z] [TopologicalSpace Z]
    [Group Γ] [TopologicalSpace Γ] {H : Subgroup Z} {V : Subgroup Γ}
    {f g : Z → ℂ} {x y : Z}

theorem positive_iff : IsUnitaryRepCharacter f ↔ f ∈ Spectrum.positive Z := by
  constructor
  · rintro ⟨n,ρ,rfl⟩
    exact (Spectrum.of_rep ρ).property
  · intro a
    obtain ⟨n,ρ,r⟩ := Spectrum.exists_rep ⟨f,a⟩
    exact ⟨n,ρ,congrArg Subtype.val r⟩

structure Line (H : Subgroup Z) (f : Z → ℂ) : Prop where
  char : IsCharacterOn₂ H f
  unit : f 1 = 1

theorem Line.factor (a : Line H f) :
    ∃ r : H →ₜ* Spectrum.U 1, ∀ z : H, (r z).val 0 0 = f z := by
  obtain ⟨n,r,l⟩ := a.char
  have d := congrFun l (1 : H)
  simp [GeneralLinearForms.Unique.tr,a.unit] at d
  have t : n = 1 := by exact_mod_cast d
  subst n
  exact ⟨r,fun z => by simpa [GeneralLinearForms.Unique.tr,Matrix.trace] using congrFun l z⟩

theorem Line.mul (a : Line H f) (m : x ∈ H) (n : y ∈ H) :
    f (x*y) = f x * f y := by
  obtain ⟨r,e⟩ := a.factor
  change f ((⟨x,m⟩ * ⟨y,n⟩ : H) : Z) = f ((⟨x,m⟩ : H) : Z) * f ((⟨y,n⟩ : H) : Z)
  rw [← e,← e,← e,map_mul]
  simp [Matrix.mul_apply]

theorem Line.norm (a : Line H f) (m : x ∈ H) : ‖f x‖ = 1 := by
  obtain ⟨r,e⟩ := a.factor
  have b := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0)
    (Matrix.mem_unitaryGroup_iff'.mp (r ⟨x,m⟩).property)
  simp [Matrix.mul_apply,e] at b
  have h := congrArg (fun z : ℂ => ‖z‖) b
  simp at h
  nlinarith [norm_nonneg (f x)]

end Twisted
end ReturnComparison.Gaussian
