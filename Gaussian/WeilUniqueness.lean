import Gaussian.WeilClasses

/-! Uniqueness over a fixed Weil group. No time, compact subgroup,
Frobenius or higher field condition is imposed on the second map. -/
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

open GaussianFoundations.Zeros (URep Irr toKer)
variable [CompactSpace B] [TopologicalSpace.MetrizableSpace B]
  {e : D.Z ≃ₜ* D'.Z}

variable [CompactSpace A]

theorem rational_uniqueness (h : W.IsWeil)
    (q : Surjective φ) (l : ∀ z, W.gal (φ z) = D.gal z)
    (k : ∀ z, W.gal (φ' z) = D'.gal z)
    (u : D.Laws baseQ) (u' : D'.Laws baseQ)
    (iso : Isogenous S.frobenius T.frobenius S.γ T.γ)
    (d : CentralKernel.Separated (Der B))
    (r : CentralKernel.Preserves S.frobenius T.frobenius S.γ T.γ w)
    (s : ∀ z, φ' (S.lift T w z) = φ z)
    (t : ∀ z, φ' (e z) = φ z) (m : CenteredLabels T e) :
    ∃ y : D'.Z, φ' y = 1 ∧ ∀ z, e z = y * S.lift T w z * y⁻¹ := by
  obtain ⟨v,rfl,b⟩ := recover_lift S T (detect_time S T h q s t)
    (labels_to_classes S T u u' r m)
  have a := transport_keeps S T r l k t b
  obtain ⟨o,_,j⟩ := CentralKernel.lift iso d
  obtain ⟨g,p,f⟩ := j w r
  obtain ⟨g',p',f'⟩ := j v a
  have n : g⁻¹*g' ∈ componentMapKernel S.γ := mul_mem (inv_mem p) p'
  have c (x) : v x = w (g⁻¹*g'*x*(g⁻¹*g')⁻¹) := by
    rw [f',f]
    congr 1
    group
  have z := ambiguity S T h q l s t n c
  refine ⟨_,(s _).trans z,fun x => ?_⟩
  rw [lifts_conjugate S T c,map_mul,map_mul,map_inv]

end WeilDescent
end ReturnComparison.Gaussian
