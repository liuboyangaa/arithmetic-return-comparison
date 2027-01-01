import Gaussian.ForgetsTime

/-! The Galois readout in the splitting is forced. In particular
the modulus field of the original Compact predicate suffices. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GeneralLinearForms.Unique GaussianFoundations Function Set Filter Topology
open LocalLanglandsTheory
open scoped Classical
namespace Parameters
open Twisted
variable {D D' : Datum} {K : Type} [Field K] [NumberField K] {η : K →+* Qb}
    {u : Spectrum.positive (fieldGroup D η)} {u' : Spectrum.positive (fieldGroup D' η)}
variable {e : D.Z ≃ₜ* D'.Z} {f g : D.Z → ℂ}
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

namespace Clock
variable (S : Clock D G) (T : Clock D' H) {w : G ≃ₜ* H}

omit [IsTopologicalGroup G] in
theorem from_modulus (q : D.Z ≃ₜ* Time × G)
    (m : ∀ (p : Nat.Primes) (σ : GQ) (n : ℤ) (c : SU2), Deg (D.P p) p σ n →
      (q (D.w p σ * D.s p c)).1.toAdd = n * Real.log p) :
    ∃ S : Clock D G, S.f = q := by
  let k : Time × G →ₜ* GQ := (galmap D).comp ⟨q.symm.toMonoidHom,q.symm.continuous⟩
  let r : G →ₜ* GQ := k.comp ⟨MonoidHom.inr _ _,continuous_const.prodMk continuous_id⟩
  refine ⟨⟨q,m,r,fun z => ?_⟩,rfl⟩
  change k (1,(q z).2) = D.gal z
  exact (forgets_first k (q z)).trans (congrArg D.gal (q.symm_apply_apply z))

omit [IsTopologicalGroup G] in
theorem forced_readout {U : Clock D G} (h : S.f = U.f) : S.γ = U.γ := by
  apply DFunLike.ext
  intro x
  have r := (S.gal (U.f.symm (1,x))).trans (U.gal _).symm
  simpa [h] using r

end Clock
end Parameters
end ReturnComparison.Gaussian
