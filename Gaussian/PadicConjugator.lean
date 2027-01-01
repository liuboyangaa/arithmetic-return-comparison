import Gaussian.AllReal
import Gaussian.UpperNumbering

/-! A conjugacy of the global readouts forces a single p-adic Galois
conjugator on every local element. A single nonidentity readout pins
down the algebraic prime. -/
noncomputable section
namespace ReturnComparison.Gaussian
open QuaternionForms QuaternionForms.Translations
open GaussianFoundations GaussianFoundations.Laurent Function Topology Set
namespace ClosureComparison
variable {K L J G H : Type} [CField K] [CField L] [CField J]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  {α : Translations K Flow.line} {β : Translations L (Flow.line × G)}
  {δ : Translations J (Flow.line × H)} {i : K →ₒ L} {j : K →ₒ J}
  {f : L →ₒ J}
  {q : (Flow.line × H) ≃ₜ* (Flow.line × G)}
  {o : α.Place} {C : o.Completion} {T : Largest C}
  {o' : α.Place} {B : o'.Completion} {P : Largest B}
open GaussianFoundations.Lie QuaternionForms.Spin

open ShtukaTheory QuaternionForms.Weil QuaternionForms.Weil.Numbers
variable {p : Nat.Primes} [Fact (p : ℕ).Prime]

theorem arithmetic_conjugator
    (ι τ : Qbar →ₐ[ℚ] PadicAlgCl p) (g : GalQ)
    (γ : WeilGroup p ≃ₜ* WeilGroup p)
    (h : ∀ t, res τ t * g = g * res ι (γ t)) :
    ∃ σ : PadicAbsoluteGaloisGroup p, ∀ t,
      WeilGroup.gal (γ t) = σ * WeilGroup.gal t * σ⁻¹ := by
  obtain ⟨a,b⟩ := exists_gal_comp ι.toRingHom τ.toRingHom
  obtain rfl : τ = ι.comp a := AlgHom.ext fun x => (b x).symm
  have k (t) : res ι (γ t) = (a * g)⁻¹ * res ι t * (a * g) := by
    have m := h t
    change PadicAbsoluteGaloisGroup.restrict (ι.comp a) _ * g = _ at m
    rw [restrict_comp] at m
    change a⁻¹ * res ι t * a * g = _ at m
    have r := congrArg (g⁻¹ * ·) m
    rw [inv_mul_cancel_left] at r
    rw [← r]
    group
  obtain ⟨x,d⟩ := QuaternionForms.Local.deg_surjective (p := p) 1
  have n : res ι (γ x) ≠ 1 := by
    intro l
    have j : Injective (res ι) := (restrict_injective ι).comp QuaternionForms.Local.gal_injective
    have one := (γ.map_eq_one_iff).mp ((map_eq_one_iff _ j).mp l)
    simp [one,WeilGroup.deg] at d
  have m : (a * g)⁻¹ • padicMark ι = padicMark ι := by
    apply fixed_unique n _ (fixed_res ι _)
    rw [k,mul_smul,mul_smul,smul_inv_smul,fixed_res]
  obtain ⟨σ,e⟩ : (a * g)⁻¹ ∈ (PadicAbsoluteGaloisGroup.restrict ι).range := by
    apply QuaternionForms.Weil.Numbers.mem_range
    intro x z
    rw [← padic_abs,fixed_abs m,padic_abs]
    exact z
  refine ⟨σ,fun t => restrict_injective ι ?_⟩
  rw [map_mul,map_mul,map_inv,e,inv_inv]
  exact k t

end ClosureComparison
end ReturnComparison.Gaussian
