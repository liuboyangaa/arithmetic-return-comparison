import Gaussian.JointCompact

noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent.Native
open GaussianFoundations GaussianFoundations.Ideles
open QuaternionForms QuaternionForms.Weil QuaternionForms.Weil.Numbers
open GeneralLinearForms.MainStatements₂
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open GeneralLinearForms.Unique (Cpt Der Hilbert)
open RamanujanSelberg (Pl q)
open LocalLanglandsTheory NumberField Filter Function
open Parameters Realization Spectrum
open scoped Classical Pointwise ComplexConjugate
variable {W : Candidate} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
    {L M : Langlands} {A B : Cpt} {v : Pl K} {p : Nat.Primes} {n d m : ℕ}
    {P : Isobaric K} {x : L.Z} {σ : GQ}


open GeneralLinearForms.Unique (St_weil)
open GeneralLinearForms.MainStatements₂.LanglandsGroupUniqueness (TateLifts IsModel)
variable (s : Shape.Splitting L) (t : Shape.Splitting M)
    {φ : L.Z →ₜ* W.W} {ψ : M.Z →ₜ* W.W}

open MixedMoments
open GeneralLinearForms.Unique (IsUnitaryRepCharacter Alike)

open JointDiagrams
variable {F : L.Z → M.Z}


def degreeMap (p : Nat.Primes) : WeilDeligne p.val →* Multiplicative ℤ :=
  (MonoidHom.snd _ _).comp ((Weil p.val).subtype.comp (MonoidHom.fst _ _))

def FirstArgs (p : Nat.Primes) := {z : WeilDeligne p.val // WeilGroup.deg z.1 = 1}

theorem at_first {H : Type} [Group H] (a b : WeilDeligne p.val →* H)
    (k : ∀ z : FirstArgs p, a z.val = b z.val) : ∀ z, a z = b z := by
  obtain ⟨w,r⟩ := QuaternionForms.Local.deg_surjective (p := p) 1
  let t : WeilDeligne p.val := (w,1)
  let d := degreeMap p
  have j : d t = Multiplicative.ofAdd 1 := congrArg Multiplicative.ofAdd r
  have l : a t = b t := k ⟨t,r⟩
  intro z
  let n := -(d z).toAdd
  have u : d (z * t^n * t) = Multiplicative.ofAdd 1 := by
    rw [map_mul,map_mul,map_zpow,j]
    apply Multiplicative.toAdd.injective
    simp [n]
  have e := k ⟨z * t^n * t,congrArg Multiplicative.toAdd u⟩
  change a (z * t^n * t) = b (z * t^n * t) at e
  rw [map_mul,map_mul,map_zpow,l,map_mul b,map_mul b,map_zpow] at e
  exact mul_right_cancel (mul_right_cancel e)

abbrev Args := (Σ p : Nat.Primes, FirstArgs p) ⊕ GeneralLinearForms.MainStatements₂.WeilReal

def input (L : Langlands) : Args → L.Z
  | .inl ⟨p,z⟩ => L.fin p.val z.val
  | .inr w => L.inf w

def tag : Args → Option Nat.Primes
  | .inl ⟨p,_⟩ => some p
  | .inr _ => none

def LocalAt (e : L.Z ≃ₜ* M.Z) (c : Option Nat.Primes → M.Z) : Prop :=
  (∀ (p : Nat.Primes) z, e (L.fin p.val z) =
    c (some p) * M.fin p.val z * (c (some p))⁻¹) ∧
  ∀ w, e (L.inf w) = c none * M.inf w * (c none)⁻¹

theorem sample_places {e : L.Z ≃ₜ* M.Z} {c : Option Nat.Primes → M.Z} :
    LocalAt e c ↔ ∀ i, e (input L i) = c (tag i) * input M i * (c (tag i))⁻¹ := by
  constructor
  · rintro ⟨f,g⟩ (⟨p,z⟩|w)
    · exact f _ _
    · exact g _
  intro h
  refine ⟨fun p => ?_,fun w => h (.inr w)⟩
  exact at_first (p := p) (e.toMonoidHom.comp (L.fin p.val).toMonoidHom)
    ((MulAut.conj (c (some p))).toMonoidHom.comp (M.fin p.val).toMonoidHom)
    (fun z => h (.inl ⟨p,z⟩))

end WeilDescent.Native
end ReturnComparison.Gaussian
