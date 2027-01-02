import Gaussian.JointArguments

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


variable {U : Type*} [TopologicalSpace U] [CompactSpace U]
    (c : U → Option Nat.Primes → M.Z)

def answer (M : Langlands) (c : U → Option Nat.Primes → M.Z) (i : Args) (z : U) : M.Z :=
  c z (tag i) * input M i * (c z (tag i))⁻¹

def PlaceTest (φ : L.Z →ₜ* W.W) (ψ : M.Z →ₜ* W.W) (c : U → Option Nat.Primes → M.Z) : Prop :=
  FiniteTest φ ψ (L.χ baseQ) (M.χ baseQ) (input L) (answer M c)

theorem places_iff (a : Foundations ℚ) (r : FiniteLaws L ℚ) (q : FiniteLaws M ℚ)
    (u : Shape.Shape L) (v : Shape.Shape M)
    (h : W.IsWeil) (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ)
    (l : Continuous c) :
    PlaceTest φ ψ c ↔ ∃ e, Compatible s t φ ψ e ∧ ∃ z, LocalAt e (c z) := by
  have b (i : Args) : Continuous (answer M c i) := by
    have k : Continuous (fun z => c z (tag i)) := (continuous_apply _).comp l
    exact (k.mul continuous_const).mul k.inv
  simp only [PlaceTest,joint_iff s t (input L) (answer M c) a r q u v h m n b,
    sample_places,answer]

def Pinned (ψ : M.Z →ₜ* W.W)
    (c : Option Nat.Primes → ψ.toMonoidHom.ker) (i : Option Nat.Primes) : M.Z := (c i).val

theorem pinned_iff (a : Foundations ℚ) (r : FiniteLaws L ℚ) (q : FiniteLaws M ℚ)
    (u : Shape.Shape L) (v : Shape.Shape M)
    (h : W.IsWeil) (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ) :
    PlaceTest φ ψ (Pinned ψ) ↔
      ∃ e, Compatible s t φ ψ e ∧ ∃ z, LocalAt e z ∧ ∀ i, ψ (z i) = 1 := by
  have : CompactSpace ψ.toMonoidHom.ker :=
    isCompact_iff_compactSpace.mp (compact_fibres t n 1)
  rw [places_iff s t (Pinned ψ) a r q u v h m n (continuous_pi fun i =>
    (continuous_apply i).subtype_val)]
  constructor
  · rintro ⟨e,b,z,l⟩
    exact ⟨e,b,Pinned ψ z,l,fun i => (z i).2⟩
  · rintro ⟨e,b,z,l,k⟩
    exact ⟨e,b,fun i => ⟨z i,k i⟩,l⟩

end WeilDescent.Native
end ReturnComparison.Gaussian
