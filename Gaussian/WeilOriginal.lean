import Gaussian.WeilComparison

/-! Read the actual MainStatements₂.Langlands structure as frames.
The two p-adic Weil–Deligne groups have definitionally equal carriers
and laws, including the sign of degree. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Ideles
open QuaternionForms QuaternionForms.Weil QuaternionForms.Weil.Numbers
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate PlaceOf atPlace)
open RamanujanSelberg (Pl)
open LocalLanglandsTheory NumberField Filter Topology Function
open scoped Pointwise ComplexConjugate
open Parameters Realization
variable {W : Candidate} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
  {Z Y : Type} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
  [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
  {F : Frames Z} {G : Frames Y} {θ : Z →ₜ* W.W} {ψ : Y →ₜ* W.W}
  {p : Nat.Primes} {v : Pl K} {m d : ℕ} {x : Z} {σ : GQ} {a : Class K}
open GeneralLinearForms.MainStatements₂ (Langlands phase)
variable (L : Langlands)

theorem phase_line (u : ℂˣ) : phase (complexLine u) ≠ 0 := by
  unfold phase
  have a : ((complexLine u).val.val.re : ℂ) + (complexLine u).val.val.imI * Complex.I =
      (u : ℂ) := Complex.re_add_im _
  rw [a]
  exact div_ne_zero u.ne_zero (by exact_mod_cast norm_ne_zero_iff.mpr (complexLine u).val.ne_zero)

def original : Frames L.Z where
  π := L.gal
  onto := L.onto
  adic p := L.fin p.val
  real := L.inf
  emb p := (L.padic p.val).toRatAlgHom
  e := L.complex
  sees p w a := by
    apply AlgEquiv.ext
    intro x
    apply (L.padic p.val).injective
    refine (L.gal_fin p.val (w,a) x).trans ?_
    exact (PadicAbsoluteGaloisGroup.restrict_apply (L.padic p.val).toRatAlgHom
      (WeilGroup.gal w) x).symm
  trivial u := by
    apply AlgEquiv.ext
    intro x
    apply L.complex.injective
    exact (L.gal_inf (complexLine u) x).trans (ite_eq_right (phase_line u))
  conjAt x := by
    exact (L.gal_inf jReal x).trans (ite_eq_left (show phase jReal = 0 by simp [phase,jReal]))

theorem original_link {φ : L.Z →ₜ* W.W} (r : W.IsQuotient L φ) : Linked (original L) φ :=
  ⟨fun z => (r.characters z).1,fun p => r.finite p.val⟩

end WeilDescent
end ReturnComparison.Gaussian
