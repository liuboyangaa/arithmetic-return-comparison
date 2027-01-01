import Gaussian.UpperStart
import Gaussian.RamificationLimit

/-! The natural topological group on the limit of actual local
ramification subgroups, with all restriction maps imposed. -/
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

theorem quotient_span {P T U : Type*} [Group P] [TopologicalSpace P]
    [Group T] [TopologicalSpace T]  [Group U] [TopologicalSpace U]
    (f : P →ₜ* T) (g : P →ₜ* U) (hf : IsQuotientMap f) (kg : IsQuotientMap g)
    (r : ∀ z w, f z = f w ↔ g z = g w) :
    ∃! e : T ≃ₜ* U, ∀ z, e (f z) = g z := by
  obtain ⟨s,b⟩ := hf.surjective.hasRightInverse
  obtain ⟨t,d⟩ := kg.surjective.hasRightInverse
  have a (z) : g (s (f z)) = g z := (r _ _).mp (b _)
  have l (z) : f (t (g z)) = f z := (r _ _).mpr (d _)
  have c : Continuous (g ∘ s) := by
    rw [hf.continuous_iff,
        show (g ∘ s) ∘ f = g from funext a]
    exact g.continuous
  have j : Continuous (f ∘ t) := by
    rw [kg.continuous_iff,
        show (f ∘ t) ∘ g = f from funext l]
    exact f.continuous
  let e : T ≃ₜ* U :=
    { toFun := g ∘ s
      invFun := f ∘ t
      left_inv := fun z => (l (s z)).trans (b z)
      right_inv := fun z => (a (t z)).trans (d z)
      map_mul' := by
        intro u v
        obtain ⟨x,rfl⟩ := hf.surjective u
        obtain ⟨y,rfl⟩ := hf.surjective v
        simp only [Function.comp_apply,← map_mul f,a,map_mul g]
      continuous_toFun := c
      continuous_invFun := j }
  refine ⟨e,a,fun E m => ?_⟩
  ext y
  obtain ⟨z,rfl⟩ := hf.surjective y
  exact (m z).trans (a z).symm

namespace Layer
variable {a : φ.PresentsCover N α} {I : Type*} (J : I → Layer a)

def ramLimit (x : α.Place) (s : ℝ) : Subgroup (∀ i, (J i).group) where
  carrier := {g | compatibleElements J g ∧
    ∀ i (C : ((J i).read x).Completion), g i ∈ geoRam C s}
  one_mem' := ⟨fun _ _ π _ => map_one π.hom,fun _ C => (geoRam C s).one_mem⟩
  inv_mem' := by
    rintro g ⟨c,b⟩
    exact ⟨fun i j π r => (map_inv π.hom (g j)).trans (congrArg Inv.inv (c i j π r)),
      fun i C => (geoRam C s).inv_mem (b i C)⟩
  mul_mem' := by
    rintro g h ⟨c,b⟩ ⟨d,e⟩
    exact ⟨fun i j π r => (map_mul π.hom (g j) (h j)).trans
      (congrArg₂ (· * ·) (c i j π r) (d i j π r)),
      fun i C => (geoRam C s).mul_mem (b i C) (e i C)⟩

def ramHom (n : x.IsOver p) (B : x.Completion) (s : ℝ) :
    geoRam B s →ₜ* ramLimit J x s where
  toFun := ramRecord J n B s
  map_one' := Subtype.ext (funext fun i => map_one (J i).proj.hom)
  map_mul' z w := Subtype.ext (funext fun i => map_mul (J i).proj.hom z.val w.val)
  continuous_toFun := Continuous.subtype_mk
    (continuous_pi fun i => (J i).proj.hom.continuous.comp continuous_subtype_val) _

end Layer

end ReturnComparison.Gaussian
