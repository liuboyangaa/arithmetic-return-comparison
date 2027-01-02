import Gaussian.NativeRational

/-! Compactness in the topology of pointwise convergence.
Constraints may involve entire diagrams of fields or local maps at once.
No directedness or countability assumption on the index set. -/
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

variable {e f : L.Z ≃ₜ* M.Z}
    {a : fieldGroup (original L).datum i ≃ₜ* fieldGroup (original M).datum i}

open Set

theorem compact_compatible (v : Shape.Shape M) (h : W.IsWeil)
    (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ)
    (j : CentralKernel.Separated (Der (factor t))) (q : FiniteLaws M ℚ)
    (c : Compatible s t φ ψ e) :
    IsCompact {F : L.Z → M.Z | ∃ f, Compatible s t φ ψ f ∧ F = ⇑f} := by
  let k (d : M.Z) : L.Z → M.Z := fun z => d * e z * d⁻¹
  have p : Continuous k := continuous_pi fun _ => by unfold k;fun_prop
  have b : IsCompact {d : M.Z | ψ d = 1} :=
    kernel_compact (splitClock t) (original_below M n)
  convert b.image p using 1
  ext F
  constructor
  · rintro ⟨f,w,rfl⟩
    obtain ⟨y,l,r⟩ := (rational_orbit s t v h m n j q c).mp
      ((rational_iff s t v h m n j q c).mpr w)
    exact ⟨y,l,(funext r).symm⟩
  · rintro ⟨y,l,rfl⟩
    let f := translate (D := (original L).datum) (D' := (original M).datum) e y
    have r (z : L.Z) : f z = k y z :=
      translate_apply (D := (original L).datum) (D' := (original M).datum) e y z
    exact ⟨f,inner_compatible s t q n c l r,(funext r).symm⟩

theorem closed_tests {ι : Type*} (C : ι → Set (L.Z → M.Z)) (b : ∀ a, IsClosed (C a))
    (v : Shape.Shape M) (h : W.IsWeil) (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ)
    (j : CentralKernel.Separated (Der (factor t))) (q : FiniteLaws M ℚ) :
    (∃ f, Compatible s t φ ψ f ∧ ∀ a, ⇑f ∈ C a) ↔
      ∀ d : Finset ι, ∃ f, Compatible s t φ ψ f ∧ ∀ a ∈ d, ⇑f ∈ C a := by
  constructor
  · rintro ⟨f,w,r⟩ d
    exact ⟨f,w,fun a _ => r a⟩
  intro p
  obtain ⟨e,c,_⟩ := p ∅
  have u := compact_compatible s t v h m n j q c
  have w (d : Finset ι) :
      ({F : L.Z → M.Z | ∃ f, Compatible s t φ ψ f ∧ F = ⇑f} ∩ ⋂ a ∈ d, C a).Nonempty := by
    obtain ⟨f,l,z⟩ := p d
    exact ⟨_,⟨f,l,rfl⟩,mem_iInter.mpr fun a => mem_iInter.mpr (z a)⟩
  obtain ⟨_,⟨f,l,rfl⟩,z⟩ := u.inter_iInter_nonempty C b w
  exact ⟨f,l,mem_iInter.mp z⟩

end WeilDescent.Native
end ReturnComparison.Gaussian
