import Gaussian.FieldPoint

/-! A point with geometric periods is identified at the level of every
original-field test, not just its absolute Galois projection. -/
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
variable {Δ : Lin} [Tensor Δ] {P : CoverPoint N Δ}

theorem length_over (l : Z.HasLength o.D (Real.log p)) : o.IsOver p := by
  obtain ⟨z,m,h⟩ := l.mem
  apply Set.Subset.antisymm
  · rintro _ ⟨u,rfl⟩
    obtain ⟨n,e⟩ := l.dvd u u.2
    exact ⟨n,show (n : ℤ) • Real.log p = Z.pos u by simpa using e.symm⟩
  · rintro _ ⟨n,rfl⟩
    exact ⟨⟨z^n,o.D.zpow_mem m n⟩,show Z.pos (z^n) = (n : ℤ) • Real.log p by simp [h]⟩

variable [Integers.Large Λ]

theorem period_place (a : φ.PresentsCover N α) (P : CoverPoint N Δ)
    (l : Z.HasLength P.periods (Real.log p)) :
    ∃ o : α.Place, o.IsOver p ∧ P.periods = o.D := by
  have := a.algClosed N.act.constants_le
  obtain ⟨_,_,_,_,_,G⟩ := a.globalCurve
  obtain ⟨_,_,z,_,h⟩ := chart_special a P
  have e := chart_periods a h
  have t : α.periods z ≠ ⊥ := by
    obtain ⟨σ,m,k⟩ := l.mem
    intro b
    rw [e,b,Subgroup.mem_bot] at m
    exact l.pos.ne (by simpa [m] using k)
  obtain ⟨o,r⟩ := G.some.exists_place t
  have k (b) : z.const (o.z b) = z b :=
    (Special.map_apply ..).symm.trans (congrArg (fun f : Special L _ => f b) r)
  have d : P.periods = o.D := by
    rw [e]
    ext σ
    exact ⟨fun m b => z.const.injective ((k _).trans ((m b).trans (k b).symm)),
      fun m b => (k _).symm.trans ((congrArg z.const (m b)).trans (k b))⟩
  exact ⟨o,length_over (d ▸ l),d⟩

def Step (α : Translations L Z) (p : Nat.Primes) (z : Z) : Prop :=
  Z.pos z = Real.log p ∧ ∃ o : α.Place, o.IsOver p ∧ z ∈ o.D

theorem frobenius_iff_step (a : φ.PresentsCover N α) (h : CoversGal N γ)
    {z : Z} : IsFrobenius N p z ↔ Step α p z := by
  constructor
  · rintro ⟨e,Δ,_,P,m,l⟩
    obtain ⟨o,b,r⟩ := period_place a P l
    exact ⟨e,o,b,r ▸ m⟩
  rintro ⟨t,o,b,m⟩
  obtain ⟨w,_,Δ,_,P,_,l⟩ := exists_frobenius N p
  obtain ⟨x,y,r⟩ := period_place a P l
  obtain ⟨g,rfl⟩ := (all_points a h p).2.2.1 _ _ y b
  have f : IsFrobenius N p (g⁻¹ * z * g) :=
    ⟨by simp [t],Δ,_,P,r.ge (x.mem_D_smul.mp m),l⟩
  simpa [mul_assoc] using f.conj g

end Spectrum

end ReturnComparison.Gaussian
