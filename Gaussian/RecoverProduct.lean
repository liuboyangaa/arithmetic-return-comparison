import Gaussian.FieldClasses

/-! For an arbitrary isomorphism at a single field the centered
character tests kill a possible shear from time into the compact group. -/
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

theorem recover_product {H : Type} [Group H] [TopologicalSpace H]
    (e : Time × H ≃ₜ* Time × H) (p : ∀ x, (e x).1 = x.1)
    (q : ∀ x, IsConj x.2 (e x).2) :
    ∃ v : H ≃ₜ* H, ∀ x, e x = (x.1,v x.2) := by
  have l (t : Time) : e (t,1) = (t,1) := by
    apply Prod.ext (p _)
    exact isConj_one_left.mp (q (t,1)).symm
  let f (x : H) := (e (1,x)).2
  have r (x : Time × H) : e x = (x.1,f x.2) := by
    refine Prod.ext (p _) ?_
    have h := map_mul e (x.1,1) (1,x.2)
    rw [l, show (x.1,(1 : H)) * ((1 : Time),x.2) = x by simp] at h
    exact (congrArg Prod.snd h).trans (one_mul _)
  let u (x : H) := (e.symm (1,x)).2
  have s (x : H) : e (1,x) = (1,f x) := r _
  let v : H ≃ₜ* H := ContinuousMulEquiv.mk' (Homeomorph.mk
    ⟨f,u,fun x => by dsimp only [u]; rw [← s, e.symm_apply_apply],
      fun x => by
        have j := r (e.symm (1,x))
        rw [e.apply_symm_apply] at j
        exact congrArg Prod.snd j.symm⟩
    (e.continuous.comp (continuous_const.prodMk continuous_id)).snd
    (e.symm.continuous.comp (continuous_const.prodMk continuous_id)).snd)
    (fun x y => show f (x*y) = f x*f y by
      have j := map_mul e (1,x) (1,y)
      rw [show ((1 : Time),x) * (1,y) = (1,x*y) by simp] at j
      exact congrArg (fun p : Time × H => p.2) j)
  exact ⟨v,r⟩

end WeilDescent

end ReturnComparison.Gaussian
