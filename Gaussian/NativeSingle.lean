import Gaussian.NativeComparison

/-! Single-field rigidity uses only the automorphic direction of
the target bijection at that field, without any label law on the
source and without a preexisting global comparison. -/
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
variable {D : LocalLanglandsTheory.Datum} {θ : D.Z →ₜ* W.W}
    {a b : fieldGroup D i ≃ₜ* fieldGroup (original M).datum i}

theorem classes_at (T : Parameters.Clock (original M).datum B) (k : M.Bijection i)
    (w : ∀ P : Isobaric K, ∀ z, M.χ i P (a z).val = M.χ i P (b z).val) (z : fieldGroup D i) :
    IsConj (atCompact T i (a z)) (atCompact T i (b z)) := by
  apply compact_classes
  intro ρ _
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
  have d := (u (a z)).trans ((w P z).trans (u (b z)).symm)
  change (localCentered T ρ (a z).val).trace = (localCentered T ρ (b z).val).trace at d
  rw [local_trace,local_trace,← local_val,← local_val]
  exact d

theorem single_native (k : M.Bijection i) (v : Shape.Shape M)
    (h : W.IsWeil) (n : W.IsQuotient M ψ) (j : TateLifts M.Z)
    (p : ExactOn (D := D) (D' := (original M).datum) θ ψ a)
    (q : ExactOn (D := D) (D' := (original M).datum) θ ψ b)
    (w : ∀ P : Isobaric K, ∀ z, M.χ i P (a z).val = M.χ i P (b z).val) :
    ∃ y : M.Z, ψ y = 1 ∧ ∀ z, (b z).val = Mul.mul (α := M.Z) y (a z).val * y⁻¹ := by
  obtain ⟨t⟩ := v.split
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
    exact classes_at T k w z
  obtain ⟨d,f,c⟩ := field_inner_one T o (original_hilbert M T h o n) (tate_separates t j)
    g.gal (original_below M n) r l
  refine ⟨sec T d,derived_kernel T o h g.gal f,fun z => ?_⟩
  rw [← u]
  exact c _

end WeilDescent.Native
end ReturnComparison.Gaussian
