import Gaussian.WeilUniqueness

/-! Every allowed conjugation gives a comparison on all fields. -/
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

variable {e : D.Z ≃ₜ* D'.Z}

omit [IsTopologicalGroup B] in
theorem adjusted [CompactSpace A]
    (l : ∀ z, W.gal (φ z) = D.gal z)
    (h : Correspondence D baseQ) (h' : Correspondence D' baseQ)
    (r : CentralKernel.Preserves S.frobenius T.frobenius S.γ T.γ w)
    (s : ∀ z, φ' (S.lift T w z) = φ z)
    (m : ∃ y, φ' y = 1 ∧ ∀ x, e x = y * S.lift T w x * y⁻¹) :
    (∀ z, φ' (e z) = φ z) ∧ RationalComparison D D' e ∧
      ∀ z, T.f (e z) = ((S.f z).1, (T.f (e (sec S (S.f z).2))).2) := by
  obtain ⟨y,b,f⟩ := m
  obtain ⟨g,rfl⟩ := (S.lift T w).surjective y
  rw [s] at b
  have j : S.γ (S.f g).2 = 1 := by rw [S.gal,← l,b,map_one]
  have c : e = S.lift T (adjust w (S.f g).2) := by
    ext x
    rw [f,lift_adjust,map_mul,map_mul,map_inv]
  refine ⟨fun z => ?_,?_,fun z => ?_⟩
  · rw [f,map_mul,map_mul,map_inv,s,s,b,one_mul,inv_one,mul_one]
  · rw [c]
    exact S.of_keeps T h h' (preserves_adjust r j)
  · rw [c,S.lifted,S.lifted,sec_val]

end WeilDescent
end ReturnComparison.Gaussian
