import Gaussian.NativeKernel

/-! Only time-trivial irreducible characters on the chosen field
are tested. The test uses the target label and its compact factor,
without asking for any extension to the global group. -/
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

open OpenGroups
open GaussianFoundations.Zeros (URep)
variable {D : LocalLanglandsTheory.Datum} {θ : D.Z →ₜ* W.W}
    {a b : fieldGroup D i ≃ₜ* fieldGroup (original M).datum i}

def Centered (t : Shape.Splitting M) (i : K →+* Qb) (P : Isobaric K) : Prop :=
  ∃ ρ : URep (Flow.prod (slice (splitClock t) i)), ρ.Irreducible ∧
    ∀ z : fieldGroup (original M).datum i,
      M.χ i P z.val = ρ.char (Flow.inr _ (atCompact (splitClock t) i z))

theorem realizes_centered (k : M.Bijection i)
    (ρ : URep (Flow.prod (slice (splitClock t) i))) (p : ρ.Irreducible) :
    ∃ P, Centered t i P ∧ ∀ z : fieldGroup (original M).datum i,
      M.χ i P z.val = ρ.char (Flow.inr _ (atCompact (splitClock t) i z)) := by
  let T := splitClock t
  have m : ∀ f : positive (fieldGroup (original M).datum i), ∃ P, Records M i P f := by
    unfold Records
    change ∀ f : positive (↥(show Subgroup M.Z from fieldGroup (original M).datum i)),
      ∃ P, ∀ z, f.val z = M.χ i P z.val
    rw [← same_group]
    intro f
    obtain ⟨n,τ,rfl⟩ := Spectrum.exists_rep f
    obtain ⟨P,u,_⟩ := k.automorphic n τ
    exact ⟨P,fun z => (u z).symm⟩
  obtain ⟨P,u⟩ := m (of_matrices (local_rep T ρ))
  have w (z : fieldGroup (original M).datum i) :
      M.χ i P z.val = ρ.char (Flow.inr _ (atCompact T i z)) := by
    rw [local_trace,← local_val]
    exact (u z).symm
  exact ⟨P,⟨ρ,p,w⟩,w⟩

theorem centered_inner (k : M.Bijection i) (v : Shape.Shape M)
    (h : W.IsWeil) (n : W.IsQuotient M ψ) (j : CentralKernel.Separated (Der (factor t)))
    (p : ExactOn (D := D) (D' := (original M).datum) θ ψ a)
    (q : ExactOn (D := D) (D' := (original M).datum) θ ψ b)
    (w : ∀ P, Centered t i P → ∀ z, M.χ i P (a z).val = M.χ i P (b z).val) :
    ∃ y : M.Z, ψ y = 1 ∧ ∀ z, (b z).val = Mul.mul (α := M.Z) y (a z).val * y⁻¹ := by
  let T := splitClock t
  have o := shape_over T v
  have g := original_link M n
  let e := a.symm.trans b
  have u (z) : e (a z) = b z := by simp [e]
  have r (x) : ψ (e x).val = ψ x.val := by
    obtain ⟨z,rfl⟩ := a.surjective x
    rw [u]
    exact (q z).trans (p z).symm
  have l (x) : IsConj (atCompact T i x) (atCompact T i (e x)) := by
    obtain ⟨z,rfl⟩ := a.surjective x
    rw [u]
    apply compact_classes
    intro ρ kρ
    obtain ⟨P,c,d⟩ := realizes_centered t k ρ kρ
    exact (d _).symm.trans ((w P c z).trans (d _))
  obtain ⟨d,f,c⟩ := field_inner_one T o (original_hilbert M T h o n) j
    g.gal (original_below M n) r l
  refine ⟨sec T d,derived_kernel T o h g.gal f,fun z => ?_⟩
  rw [← u]
  exact c _

end WeilDescent.Native
end ReturnComparison.Gaussian
