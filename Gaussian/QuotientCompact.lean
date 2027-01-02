import Gaussian.QuotientFull

noncomputable section
namespace ReturnComparison.Gaussian
namespace Reduction
open WeilDescent WeilDescent.Native
open GeneralLinearForms.Unique (CentralIsogenyKernel Adapted)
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
    {L M : Langlands} {A B : Cpt} {p : Nat.Primes} {d m : ℕ}
    {P : Isobaric K} {x : L.Z} {σ : GQ}


open GeneralLinearForms.Unique (St_weil)
open GeneralLinearForms.MainStatements₂.LanglandsGroupUniqueness (TateLifts IsModel)
variable (s : Shape.Splitting L) (t : Shape.Splitting M)
    {φ : L.Z →ₜ* W.W} {ψ : M.Z →ₜ* W.W}


open GeneralLinearForms.Unique (componentMapKernel Over)
open OpenGroups
variable (v : Shape.Shape M) (h : W.IsWeil) (n : W.IsQuotient M ψ)
variable [(defect ψ).Normal]
variable [(defect φ).Normal] {e f : L.Z ⧸ defect φ ≃ₜ* M.Z ⧸ defect ψ}

open Set
variable (a : Foundations ℚ) (r : FiniteLaws L ℚ) (q : FiniteLaws M ℚ)

include v h n a r q in
theorem compact_full (c : Full φ ψ e) :
    IsCompact {F : (L.Z ⧸ defect φ) → (M.Z ⧸ defect ψ) | ∃ f, Full φ ψ f ∧ F = ⇑f} := by
  let k (d : M.Z) : (L.Z ⧸ defect φ) → (M.Z ⧸ defect ψ) :=
    fun z => projectDefect ψ d * e z * (projectDefect ψ d)⁻¹
  have p : Continuous k := continuous_pi fun _ =>
    ((projectDefect ψ).continuous.mul continuous_const).mul (projectDefect ψ).continuous.inv
  have b : IsCompact {d : M.Z | ψ d = 1} := n.proper.isCompact_preimage isCompact_singleton
  convert b.image p using 1
  ext F
  constructor
  · rintro ⟨f,w,rfl⟩
    obtain ⟨y,l,d⟩ := one_orbit v h n q (screen a r q c) (screen a r q w)
    exact ⟨y,l,(funext d).symm⟩
  · rintro ⟨y,l,rfl⟩
    let f := adjust e (e.symm (projectDefect ψ y))
    have u (z) : f z = k y z := by
      unfold f k
      rw [adjust_apply,map_mul,map_mul,map_inv,e.apply_symm_apply]
    exact ⟨f,conjugate_full n c l u,(funext u).symm⟩

include v h n a r q in
theorem closed {ι : Type*} (C : ι → Set ((L.Z ⧸ defect φ) → (M.Z ⧸ defect ψ)))
    (b : ∀ i, IsClosed (C i)) :
    (∃ f, Full φ ψ f ∧ ∀ a, ⇑f ∈ C a) ↔
      ∀ d : Finset ι, ∃ f, Full φ ψ f ∧ ∀ a ∈ d, ⇑f ∈ C a := by
  constructor
  · rintro ⟨f,w,r⟩ d
    exact ⟨f,w,fun a _ => r a⟩
  intro p
  obtain ⟨e,c,_⟩ := p ∅
  have u := compact_full v h n a r q c
  have w (d : Finset ι) :
      ({F : (L.Z ⧸ defect φ) → (M.Z ⧸ defect ψ) | ∃ f, Full φ ψ f ∧ F = ⇑f} ∩ ⋂ a ∈ d, C a).Nonempty := by
    obtain ⟨f,l,z⟩ := p d
    exact ⟨_,⟨f,l,rfl⟩,mem_iInter.mpr fun a => mem_iInter.mpr (z a)⟩
  obtain ⟨_,⟨f,l,rfl⟩,z⟩ := u.inter_iInter_nonempty C b w
  exact ⟨f,l,mem_iInter.mp z⟩

end Reduction
end ReturnComparison.Gaussian
