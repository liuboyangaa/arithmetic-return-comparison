import Gaussian.FieldStabilizer

/-! Two different ambiguities. Conjugators for one map vary by
the field invariants. Its global extensions can still differ, by
that group modulo the rational invariants. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GeneralLinearForms.Unique (Cpt Der Hilbert pre IsOpenNormal)
open GaussianFoundations
open GaussianFoundations.Motives (GalQ)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open LocalLanglandsTheory NumberField Function
open Parameters Realization OpenGroups
variable {W : Candidate} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
    {D D' : LocalLanglandsTheory.Datum} {A B : Cpt}
    (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
    {φ : D.Z →ₜ* W.W} {φ' : D'.Z →ₜ* W.W}

open GaussianFoundations.Zeros (URep)
open scoped Classical

variable {e v : fieldGroup D i ≃ₜ* fieldGroup D' i}
    {f : D.Z ≃ₜ* D'.Z} {w : A ≃ₜ* B}

def translate (f : D.Z ≃ₜ* D'.Z) (y : D'.Z) := adjust f (f.symm y)

theorem translate_apply (f : D.Z ≃ₜ* D'.Z) (y : D'.Z) (z : D.Z) :
    translate f y z = y * f z * y⁻¹ := by
  rw [translate,adjust_apply,map_mul,map_mul,map_inv,f.apply_symm_apply]

theorem translate_eq {x y : D'.Z} (l : φ' x = 1) (r : φ' y = 1) :
    translate f x = translate f y ↔ x⁻¹*y ∈ fixedKernel D' φ' baseQ := by
  rw [fixed_iff]
  constructor
  · intro a
    refine ⟨by rw [map_mul,map_inv,l,r,inv_one,one_mul],fun z _ => ?_⟩
    obtain ⟨u,rfl⟩ := f.surjective z
    have k := (translate_apply f x u).symm.trans
      ((congrArg (fun g : D.Z ≃ₜ* D'.Z => g u) a).trans (translate_apply f y u))
    calc
      f u * (x⁻¹*y) = x⁻¹ * (x * f u * x⁻¹) * y := by group
      _ = x⁻¹*y*f u := by rw [k];group
  · rintro ⟨_,j⟩
    ext z
    rw [translate_apply,translate_apply]
    calc
      x*f z*x⁻¹ = x*(f z*(x⁻¹*y))*y⁻¹ := by group
      _ = y*f z*y⁻¹ := by rw [j _ (base_mem D' _)];group

omit [NumberField K] in
theorem translate_lifts (t : ∀ z, W.gal (φ' z) = D'.gal z)
    (p : GlobalLift φ φ' e f) {d : D'.Z} (k : φ' d = 1) :
    GlobalLift φ φ' e (translate f d) ↔ d ∈ fixedKernel D' φ' i := by
  have h : InducedBy e (translate f d) ↔ d ∈ fixedKernel D' φ' i := by
    have n := conjugator_fibre (e := e) (v := e) (map_one φ') k
      (fun z => by simp)
    rw [inv_one,one_mul] at n
    unfold InducedBy
    simp only [translate_apply,← p.1 _]
    exact n
  refine ⟨fun j => h.mp j.1,fun j => ⟨h.mpr j,?_⟩⟩
  obtain ⟨g,c,m,u⟩ := lift_inner t p.2.2 p.2.1 k
  have w : translate f d = g := by ext z;rw [translate_apply,u]
  rw [w]
  exact ⟨m,c⟩

end WeilDescent

end ReturnComparison.Gaussian
