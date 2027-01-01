import Gaussian.RecoverProduct

/-! Simultaneous conjugation inside the Weil kernel on one field.
Neither the field map nor the compact conjugator is assumed to
be induced by a global comparison. -/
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

variable {a : fieldGroup D' i ≃ₜ* fieldGroup D' i}

theorem field_product (l : KilledBelow D' φ') (p : ∀ z, φ' (a z).val = φ' z.val)
    (q : ∀ z, IsConj (atCompact T i z) (atCompact T i (a z))) :
    ∃ v : slice T i ≃ₜ* slice T i, ∀ z, (T.f (a z).val).1 = (T.f z.val).1 ∧
      atCompact T i (a z) = v (atCompact T i z) := by
  let f := fieldCoordinates T i
  let e := (f.symm.trans a).trans f
  have b (z) : e (f z) = f (a z) := by simp [e]
  have t (z) : (T.f (a z).val).1 = (T.f z.val).1 := by
    have h := no_time T l (z := (a z).val * z.val⁻¹)
      (by rw [map_mul,map_inv,p,mul_inv_cancel])
    rwa [map_mul,map_inv,Prod.fst_mul,Prod.fst_inv,mul_inv_eq_one] at h
  obtain ⟨v,j⟩ := recover_product e
    (fun x => by obtain ⟨z,rfl⟩ := f.surjective x;rw [b];exact t z)
    (fun x => by obtain ⟨z,rfl⟩ := f.surjective x;rw [b];exact q z)
  refine ⟨v,fun z => ⟨t z,?_⟩⟩
  exact congrArg (fun u : Time × slice T i => u.2) ((b z).symm.trans (j (f z)))

theorem compact_hits (x : slice T i) : ∃ z, atCompact T i z = x := by
  obtain ⟨z,h⟩ := (fieldCoordinates T i).surjective (1,x)
  exact ⟨z,congrArg (fun u : Time × slice T i => u.2) h⟩

theorem field_inner_one (o : GeneralLinearForms.Unique.Over T.γ)
    (b : Hilbert B) (j : CentralKernel.Separated (Der B))
    (t : ∀ z, W.gal (φ' z) = D'.gal z) (l : KilledBelow D' φ')
    (p : ∀ z, φ' (a z).val = φ' z.val)
    (q : ∀ z, IsConj (atCompact T i z) (atCompact T i (a z))) :
    ∃ d : B, d ∈ Der B ∧ ∀ z, (a z).val = sec T d * z.val * (sec T d)⁻¹ := by
  obtain ⟨v,r⟩ := field_product T l p q
  obtain ⟨d,k,y⟩ := field_inner o b j (fixing_open i) v (fun x => by
    obtain ⟨z,rfl⟩ := compact_hits T x
    rw [← (r z).2]
    exact q z) (fun x => by
    obtain ⟨z,rfl⟩ := compact_hits T x
    rw [← (r z).2]
    have h := kernel_derived T o t l (z := (a z).val * z.val⁻¹)
      (by rw [map_mul,map_inv,p,mul_inv_cancel])
    rw [map_mul,map_inv,Prod.snd_mul,Prod.snd_inv] at h
    exact h)
  refine ⟨d.val,k,fun z => T.f.injective ?_⟩
  rw [map_mul,map_mul,map_inv,sec_val]
  apply Prod.ext
  · simpa using (r z).1
  · exact congrArg (fun w : slice T i => w.val) ((r z).2.trans (y _))

end WeilDescent

end ReturnComparison.Gaussian
