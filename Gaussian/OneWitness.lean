import Gaussian.ReturnOnTop

/-! For the original Labels interface an exact witness at each prime
suffices. The exceptional set in a Lie quotient may depend on the quotient. -/
noncomputable section
namespace ReturnComparison.Gaussian
open AbelianMotives AbelianMotives.BaseExistence₄
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives
open GaussianFoundations.Integers (Cover Realisation placesOver)
open MeasureTheory Filter LanglandsGroupTheory Topology
open ShtukaTheory.ModelOverPrimes
open Grand (Arith thetaCode matrices)
open Maass RankTwoForms.Planes
open GaussianFoundations.Motives.GaloisCurveConstruction
open GaussianFoundations.Galois
open GaussianFoundations.Integers.Absolute
namespace Independent
variable {L Ω : Lin} [World L] [World Ω] {Z Y : Flow} {Θ : Integers.Theta L}
    {N : Cover Θ Z} {φ : Ext L Ω} {J : Cover (Θ.map φ.weak) Y}
    {γ : Z →ₜ* ShtukaTheory.GalQ}

variable [Integers.Large Ω] {Ψ : Integers.Theta Ω} {K : Cover Ψ Y}
    {δ : Y →ₜ* ShtukaTheory.GalQ}

theorem one_witness (h : ∀ p : Nat.Primes, ∃ y,
    LanglandsGroupTheory.IsFrobenius K p y ∧ Motives.IsFrobenius p (δ y)) :
    CoversGal K δ := by
  intro U o
  obtain ⟨H,f,lie,ker⟩ := Integers.exists_lie_hom (δ.continuous.tendsto' 1 1 (map_one δ) o)
  filter_upwards [LanglandsGroupTheory.eventually_conj K f.toContinuousMonoidHom lie]
    with p k y b
  obtain ⟨x,m,l⟩ := h p
  obtain ⟨g,e⟩ := k x y m b
  have z : Motives.IsFrobenius p (δ (g * x * g⁻¹)) := by
    rw [map_mul,map_mul,map_inv]
    exact l.conj (δ g)
  refine ⟨_,z,?_⟩
  change f y = f (g*x*g⁻¹) at e
  have r := ker ((g * x * g⁻¹)⁻¹ * y) (by rw [map_mul,map_inv,e,inv_mul_cancel])
  change δ _ ∈ U at r
  rwa [map_mul,map_inv] at r

end Independent

end ReturnComparison.Gaussian
