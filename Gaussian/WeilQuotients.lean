import Gaussian.WeilOriginal

/-! Specialization to the original quotient inputs on both sides.
The remaining automorphic and compact-factor hypotheses are explicit. -/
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
variable {A B : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace A] [CompactSpace B] [T2Space B]
    (M : Langlands)
    (S : Parameters.Clock (original L).datum A) (T : Parameters.Clock (original M).datum B)
open GeneralLinearForms.Unique (Isogenous Der)

theorem quotients (h : W.IsWeil) {φ : L.Z →ₜ* W.W} {φ' : M.Z →ₜ* W.W}
    (r : W.IsQuotient L φ) (s : W.IsQuotient M φ')
    (a : ∀ (E : Type) [Field E] [NumberField E] (j : E →+* Qb),
      (original L).datum.Laws j ∧ (original M).datum.Laws j)
    (u : Isogenous S.frobenius T.frobenius S.γ T.γ)
    (d : CentralKernel.Separated (Der B)) :
    ∃ e : A ≃ₜ* B, CentralKernel.Preserves S.frobenius T.frobenius S.γ T.γ e ∧
      (∀ z : L.Z, φ' (S.lift T e z) = φ z) ∧
      (∀ (E : Type) [Field E] [NumberField E] (j : E →+* Qb)
        (n : ℕ) (ρ : M.Z → LocalLanglandsTheory.Mat n) (P : RamanujanSelberg.RealIsobaricSum E),
        (original M).datum.Attached j ρ P ↔ (original L).datum.Attached j (ρ ∘ S.lift T e) P) :=
  exact_simultaneous S T h (original_link L r) (original_link M s) r.onto
    (fun E _ _ j => ⟨of_laws (a E j).1,of_laws (a E j).2⟩) u d

end WeilDescent
end ReturnComparison.Gaussian
