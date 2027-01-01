import Gaussian.WeilAdjusted

/-! Exact classification of all rational comparisons with the indicated
centered labels. In particular every such comparison works on every
field where the two correspondences hold. -/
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

theorem orbit (h : W.IsWeil)
    (q : Surjective φ) (l : ∀ z, W.gal (φ z) = D.gal z)
    (k : ∀ z, W.gal (φ' z) = D'.gal z)
    (u : D.Laws baseQ) (u' : D'.Laws baseQ)
    (iso : Isogenous S.frobenius T.frobenius S.γ T.γ)
    (d : CentralKernel.Separated (Der B))
    (r : CentralKernel.Preserves S.frobenius T.frobenius S.γ T.γ w)
    (s : ∀ z, φ' (S.lift T w z) = φ z) :
    ((∀ z, φ' (e z) = φ z) ∧ CenteredLabels T e) ↔
      ∃ y, φ' y = 1 ∧ ∀ x, e x = y * S.lift T w x * y⁻¹ := by
  refine ⟨fun m => rational_uniqueness S T h q l k u u' iso d r s m.1 m.2,fun j => ?_⟩
  obtain ⟨b,a,_⟩ := adjusted S T l (of_laws u) (of_laws u') r s j
  exact ⟨b,fun _ _ _ => (a.same_attached (of_laws u) (of_laws u')).mp⟩

theorem automatic (h : W.IsWeil)
    (q : Surjective φ) (l : ∀ z, W.gal (φ z) = D.gal z)
    (k : ∀ z, W.gal (φ' z) = D'.gal z)
    (u : D.Laws baseQ) (u' : D'.Laws baseQ)
    (iso : Isogenous S.frobenius T.frobenius S.γ T.γ)
    (d : CentralKernel.Separated (Der B))
    (r : CentralKernel.Preserves S.frobenius T.frobenius S.γ T.γ w)
    (s : ∀ z, φ' (S.lift T w z) = φ z)
    (t : ∀ z, φ' (e z) = φ z) (m : CenteredLabels T e) :
    (∀ z, T.f (e z) = ((S.f z).1, (T.f (e (sec S (S.f z).2))).2)) ∧
      ∀ (E : Type) [Field E] [NumberField E] (j : E →+* Qb),
        Correspondence D j → Correspondence D' j →
        ∀ (n : ℕ) (ρ : D'.Z → LocalLanglandsTheory.Mat n) (Y : RamanujanSelberg.RealIsobaricSum E),
          D'.Attached j ρ Y ↔ D.Attached j (ρ ∘ e) Y := by
  obtain ⟨_,a,b⟩ := adjusted S T l (of_laws u) (of_laws u') r s
    (rational_uniqueness S T h q l k u u' iso d r s t m)
  exact ⟨b,fun _ _ _ _ c c' _ _ _ => a.same_attached c c'⟩

end WeilDescent
end ReturnComparison.Gaussian
