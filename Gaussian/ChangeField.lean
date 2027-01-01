import Gaussian.BranchDensity

/-! Functoriality in open subgroups, their conjugates, and the
presenting cover. The target maps are defined on Galois data alone. -/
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

variable {δ : Y →ₜ* GalQ} {d : GalQ} {f : Z →ₜ* Y}
  {Λ' : Lin} [World Λ'] {Θ' : Theta Λ'} {M' : Cover Θ' Y} {ψ' : OpsIn K Λ'}

def Branch.move (d : GalQ) (b : Branch) : Branch :=
  ⟨b.p,d • b.v,by rw [AlgebraicPrime.smul_p,b.lies]⟩

def Sends (d : GalQ) (H J : Subgroup GalQ) : Prop :=
  ∀ u ∈ H, d * u * d⁻¹ ∈ J

theorem Sends.one (k : H ≤ J) : Sends 1 H J :=
  fun _ m => by simpa using k m

theorem Sends.degree (s : Sends d H J) (l : AtOne H b) : AtOne J (b.move d) := by
  intro g m
  change g • (d • b.v) = d • b.v at m
  have e : d⁻¹ * g * d ∈ stabilizer GalQ b.v := by
    rw [mem_stabilizer_iff,mul_smul,mul_smul,m,inv_smul_smul]
  simpa [mul_assoc] using s _ (l e)

theorem Sends.tendsto (s : Sends d H J) : Tendsto (Branch.move d) (pointed H) (pointed J) := by
  refine tendsto_def.mpr fun U r => ?_
  change ∀ᶠ b in pointed H, b.move d ∈ U
  change ∀ᶠ b in pointed J, b ∈ U at r
  rw [pointed,eventually_inf_principal,eventually_comap] at r ⊢
  exact r.mono fun _ k b e l => k _ e (s.degree l)

def changeField (s : Sends d H J) (u : Readout J) : Readout H :=
  u.compTendsto (Branch.move d) s.tendsto

structure Transports (α : Translations L Z) (γ : Z →ₜ* GalQ)
    (β : Translations K Y) (δ : Y →ₜ* GalQ) (f : Z →ₜ* Y) (d : GalQ) : Prop where
  compatible (z : Z) : δ (f z) * d = d * γ z
  lift (b : Branch) (z : Z) : Marked α γ b z → Marked β δ (b.move d) (f z)

def atField (t : Transports α γ β δ f d) (s : Sends d H J) : above γ H →ₜ* above δ J :=
  ⟨.mk' (fun u => ⟨f u,show δ (f u) ∈ J by
      rw [← mul_inv_eq_iff_eq_mul.mpr (t.compatible u).symm]
      exact s _ u.property⟩) (fun _ _ => Subtype.ext (map_mul f _ _)),
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

def pull (t : Transports α γ β δ f d) (s : Sends d H J) :
    positive (above δ J) →+* positive (above γ H) where
  toFun χ := ⟨χ.val ∘ atField t s,χ.property.imp fun _ k =>
    k.comp (atField t s).toMonoidHom (atField t s).continuous⟩
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl


variable [Integers.Large Λ] [Integers.Large Λ']

theorem observe_pull (a : φ.PresentsCover N α) (h : CoversGal N γ)
    (c : ψ'.PresentsCover M' β) (k : CoversGal M' δ)
    (t : Transports α γ β δ f d) (s : Sends d H J) (oJ : IsOpen (J : Set GalQ))
    (χ : positive (above δ J)) :
    observe α γ H (pull t s χ) = changeField s (observe β δ J χ) := by
  change ((fun b => χ.val (atField t s (input α γ H b))) : Readout H) =
    ↑(fun b : Branch => χ.val (input β δ J (b.move d)))
  rw [readout_eq]
  filter_upwards [all_inputs c k oJ χ] with p m b e l
  exact m (b.move d) e (s.degree l) _ (t.lift _ _ (input_marked a h l))

end Spectrum

end ReturnComparison.Gaussian
