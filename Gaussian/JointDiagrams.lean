import Gaussian.JointRecognition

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


variable {I U : Type*} [TopologicalSpace U] [CompactSpace U]
    (x : I → L.Z) (y : I → U → M.Z)

theorem joint_iff (a : Foundations ℚ) (r : FiniteLaws L ℚ) (q : FiniteLaws M ℚ)
    (u : Shape.Shape L) (v : Shape.Shape M)
    (h : W.IsWeil) (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ)
    (l : ∀ i, Continuous (y i)) :
    FiniteTest φ ψ (L.χ baseQ) (M.χ baseQ) x y ↔
      ∃ e, Compatible s t φ ψ e ∧ ∃ b : U, ∀ i, e (x i) = y i b := by
  have : T2Space M.Z := t.f.toHomeomorph.isEmbedding.t2Space
  constructor
  · intro k
    obtain ⟨f,b,g,z⟩ := JointDiagrams.limit (compact_fibres t n) n.onto (label_continuous q) l k
    obtain ⟨e,o,rfl⟩ := (detects_map s t a r q u v h m n).mp g
    exact ⟨e,o,b,z⟩
  · rintro ⟨e,c,b,d⟩
    exact JointDiagrams.finite ((detects_map s t a r q u v h m n).mpr ⟨e,c,rfl⟩) d

theorem simultaneous_iff (a : Foundations ℚ) (r : FiniteLaws L ℚ) (q : FiniteLaws M ℚ)
    (u : Shape.Shape L) (v : Shape.Shape M)
    (h : W.IsWeil) (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ)
    (l : ∀ i, Continuous (y i)) :
    (∃ e, Compatible s t φ ψ e ∧ ∃ b : U, ∀ i, e (x i) = y i b) ↔
      ∀ d : Finset I, ∃ e, Compatible s t φ ψ e ∧ ∃ b : U, ∀ i ∈ d, e (x i) = y i b := by
  constructor
  · rintro ⟨e,c,b,g⟩ d
    exact ⟨e,c,b,fun i _ => g i⟩
  · intro b
    apply (joint_iff s t x y a r q u v h m n l).mp
    intro z d j ε p
    obtain ⟨e,c,t,k⟩ := b d
    refine ⟨e,t,fun x _ => c.overW x,k,fun P _ w _ y _ x _ => ?_⟩
    rw [← c.rational,map_mul,map_mul,map_inv,dist_self]
    exact p.le

end WeilDescent.Native
end ReturnComparison.Gaussian
