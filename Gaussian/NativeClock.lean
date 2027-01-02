import Gaussian.NativeTime

/-! Rigidity of both parts of normalized time for arbitrary Weil
isomorphisms. No automorphic correspondence, auxiliary model or
separation hypothesis is required. -/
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

theorem original_weight (h : W.IsWeil) (m : W.IsQuotient L φ) (z : L.Z) :
    (s.f z).1.toAdd = pos (weight h (φ z)) := by
  obtain ⟨b,_,r⟩ := weigh_split s.f h m.onto
  obtain ⟨p,_,_,σ,c,d,_⟩ := (shape_dense s Set.univ isOpen_univ Set.univ_nonempty).exists
  let F := original L
  let x : L.Z := F.datum.w p σ * F.datum.s p c
  have v : (s.f x).1.toAdd = ((-1 : ℤ) : ℝ) * Real.log p.val :=
    (splitClock s).modulus p σ _ c d
  have y : pos (weight h (φ x)) = ((-1 : ℤ) : ℝ) * Real.log p.val :=
    local_time h (original_link L m) _ _ _ d
  have l : (s.f x).1.toAdd ≠ 0 := by
    rw [v]
    have k : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
    exact mul_ne_zero (by norm_num) (Real.log_pos k).ne'
  have w := (r x).symm.trans (y.trans v.symm)
  have t : b = 1 := mul_left_cancel₀ l (w.trans (mul_one _).symm)
  rw [r,t,mul_one]

theorem over_time (h : W.IsWeil) (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ)
    (l : ∀ z, ψ (e z) = φ z) :
    (∀ z, (t.f (e z)).1 = (s.f z).1) ∧ ∀ x : Time, e (s.f.symm (x,1)) = t.f.symm (x,1) := by
  have k (z : L.Z) : (t.f (e z)).1 = (s.f z).1 := by
    apply Multiplicative.toAdd.injective
    rw [original_weight t h n,original_weight s h m,l]
  exact ⟨k,preserve_line s t (quotient_characters M (splitClock t) h n) k⟩

theorem splitting_unique (r : Shape.Splitting L) (h : W.IsWeil) (m : W.IsQuotient L φ) :
    (∀ z, (r.f z).1 = (s.f z).1) ∧ ∀ x : Time, s.f.symm (x,1) = r.f.symm (x,1) :=
  over_time s r (e := ContinuousMulEquiv.refl L.Z) h m m (fun _ => rfl)

end WeilDescent.Native
end ReturnComparison.Gaussian
