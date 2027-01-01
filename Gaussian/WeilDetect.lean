import Gaussian.WeilWeight

/-! Recover the splitting from pointwise compact conjugacy and equality
over the same Weil group. -/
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
open GeneralLinearForms.Unique (Isogenous componentMapKernel Der)
variable {A B : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]

variable {D D' : LocalLanglandsTheory.Datum}
  (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
  {w v : A ≃ₜ* B} {φ : D.Z →ₜ* W.W} {φ' : D'.Z →ₜ* W.W}

omit [IsTopologicalGroup A] [IsTopologicalGroup B] in
theorem detect_time [CompactSpace B] (h : W.IsWeil)
    (q : Surjective φ) (s : ∀ z, φ' (S.lift T w z) = φ z)
    {e : D.Z ≃ₜ* D'.Z} (t : ∀ z, φ' (e z) = φ z) (z : D.Z) :
    (T.f (e z)).1 = (S.f z).1 := by
  have l : Surjective φ' := fun y => by
    obtain ⟨x,rfl⟩ := q y
    exact ⟨_,s x⟩
  obtain ⟨c,n,r⟩ := weight_slope T h l
  have a := r (e z)
  rw [t,← s, r, S.lifted] at a
  exact Multiplicative.toAdd.injective (mul_right_cancel₀ n a.symm)

omit [IsTopologicalGroup A] [IsTopologicalGroup B] in
theorem recover_lift {e : D.Z ≃ₜ* D'.Z}
    (a : ∀ z, (T.f (e z)).1 = (S.f z).1)
    (b : ∀ z, IsConj (w (S.f z).2) (T.f (e z)).2) :
    ∃ v : A ≃ₜ* B, e = S.lift T v ∧ ∀ x, IsConj (w x) (v x) := by
  let f (x : A) := (T.f (e (sec S x))).2
  have l (z) : sec T (T.f (e z)).2 = e (sec S (S.f z).2) := by
    have k := b (z * (sec S (S.f z).2)⁻¹)
    rw [map_mul S.f,map_inv S.f,sec_val,Prod.snd_mul,Prod.snd_inv,mul_inv_cancel,map_one] at k
    obtain ⟨u,r⟩ := isConj_iff.mp k
    simp only [mul_one,mul_inv_cancel,map_mul,map_inv,Prod.snd_mul,Prod.snd_inv] at r
    apply T.f.injective
    rw [sec_val]
    exact Prod.ext (by rw [a,sec_val]) (mul_inv_eq_one.mp r.symm)
  have g (x) : sec T (f x) = e (sec S x) := by
    have p := l (sec S x)
    rw [sec_val] at p
    exact p
  let i (y : B) := (S.f (e.symm (sec T y))).2
  have gi (y : B) : e (sec S (i y)) = sec T y := by
    have p := l (e.symm (sec T y))
    rw [e.apply_symm_apply,sec_val] at p
    exact p.symm
  let v : A ≃ₜ* B := ContinuousMulEquiv.mk' (Homeomorph.mk
    ⟨f,i,fun x => by dsimp only [i];rw [g,e.symm_apply_apply,sec_val],
      fun y => by dsimp only [f];rw [gi,sec_val]⟩
    (T.f.continuous.comp (e.continuous.comp (sec S).continuous)).snd
    (S.f.continuous.comp (e.symm.continuous.comp (sec T).continuous)).snd)
    (fun x y => show f (x*y) = f x*f y by simp [f])
  refine ⟨v,?_,fun x => ?_⟩
  · ext z
    apply T.f.injective
    rw [S.lifted]
    exact Prod.ext (a z) (by change (T.f (e z)).2 = (T.f (e (sec S (S.f z).2))).2
                             rw [← l,sec_val])
  · have h := b (sec S x)
    rw [sec_val] at h
    exact h

end WeilDescent
end ReturnComparison.Gaussian
