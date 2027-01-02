import Gaussian.NativeDiagrams

/-! A compact factor with torsion continuous characters admits no
central time line. Consequently preserving the time coordinate forces
preservation of the actual central one-parameter subgroup. -/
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

open GeneralLinearForms.Unique (s_char tr)

theorem no_central_line (u : FiniteCharacters B) (p : Time →ₜ* B)
    (k : ∀ t y, y * p t = p t * y) (r : Time) : p r = 1 := by
  apply isConj_one_left.mp
  apply (s_char B).2.2.1
  intro F a
  have z := ((s_char B).1 F).mp a
  clear a
  induction z using AddSubmonoid.closure_induction with
  | mem x w =>
    obtain ⟨n,ρ,m,rfl⟩ := w
    have h := kill_central_line ρ ((atom_iff ρ).mpr m) (det_torsion u ρ) p k r
    unfold GeneralLinearForms.Unique.tr
    rw [map_one,h]
  | zero => rfl
  | add _ _ _ _ a b => exact congrArg₂ (· + ·) a b

theorem preserve_line (u : FiniteCharacters (factor t))
    (k : ∀ z, (t.f (e z)).1 = (s.f z).1) (r : Time) :
    e (s.f.symm (r,1)) = t.f.symm (r,1) := by
  let p : Time →ₜ* (factor t) :=
    (compactPart (splitClock t)).comp ((e : L.Z →ₜ* M.Z).comp (tick (splitClock s)))
  have b (x : Time) (z : L.Z) : z * s.f.symm (x,1) = s.f.symm (x,1) * z := by
    apply s.f.injective
    rw [map_mul,map_mul,s.f.apply_symm_apply]
    exact Prod.ext (mul_comm _ _) (show (s.f z).2 * 1 = 1 * (s.f z).2 by simp)
  have c (x : Time) (y : factor t) : y * p x = p x * y := by
    obtain ⟨z,h⟩ := e.surjective (t.f.symm (1,y))
    have l : (t.f (e z)).2 = y := by rw [h,t.f.apply_symm_apply]
    have a := congrArg (fun v => t.f (e v)) (b x z)
    simp only [map_mul] at a
    rw [← l]
    exact congrArg Prod.snd a
  apply t.f.injective
  rw [t.f.apply_symm_apply]
  exact Prod.ext (by rw [k,s.f.apply_symm_apply]) (no_central_line u p c r)

end WeilDescent.Native
end ReturnComparison.Gaussian
