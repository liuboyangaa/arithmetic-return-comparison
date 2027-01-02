import Gaussian.CyclicWeights

noncomputable section
namespace ReturnComparison.Gaussian
namespace CyclicLift
open GeneralLinearForms.Unique GaussianFoundations Function Set Filter Topology
open LocalLanglandsTheory NumberField
open Parameters Spectrum WeilDescent WeilDescent.Native Twisted
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
    {D D' : LocalLanglandsTheory.Datum} {A B : Cpt}
    (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
    {Z Z' : Type} [Group Z] [Group Z'] {H : Subgroup Z} {H' : Subgroup Z'}
    {V : Subgroup GQ} {γ : Z →* GQ} {δ : Z' →* GQ}

variable {ψ : GQ → ℂ}
  {u : positive (fieldGroup D i)} {v : positive (fieldGroup D' i)}
  [Fintype (D.Z ⧸ fieldGroup D i)] [Fintype (D'.Z ⧸ fieldGroup D' i)]

theorem reindex (e : D.Z ⧸ fieldGroup D i ≃ D'.Z ⧸ fieldGroup D' i)
    (t : D.Z ⧸ fieldGroup D i → D'.Z) (p : ∀ j, D.gal j.out = D'.gal (t j))
    (q : ∀ j, QuotientGroup.mk (t j) = e j) (a : Line (fixing i) ψ)
    {x : D.Z} {y : D'.Z} (l : D.gal x = D'.gal y)
    {g : D.Z → ℂ} (b : ∀ j, g (Twisted.branch j x) = extendZero v ((t j)⁻¹ * y * t j)) :
    total (fieldGroup D i) (galmap D) ψ g x =
    total (fieldGroup D' i) (galmap D') ψ (extendZero v) y := by
  rw [sum_at e t q (a.pull (galmap D') (at_field D' i)).char (zero_char v)]
  refine Finset.sum_congr rfl fun j _ => congrArg₂ (· * ·) ?_ (b j)
  have d : galmap D (Twisted.branch j x) = galmap D' ((t j)⁻¹ * y * t j) := by
    change D.gal _ = D'.gal _
    rw [Twisted.branch,map_mul,map_mul,map_inv,p,l,map_mul,map_mul,map_inv]
  simp only [clipped,at_field,comp_apply,d]

theorem sums_uniform (a : Line (fixing i) ψ) (b : UniformLifts u v) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ s : Test baseQ, s.p = p →
      total (fieldGroup D i) (galmap D) ψ (extendZero u) (s.value D).val =
      total (fieldGroup D' i) (galmap D') ψ (extendZero v) (s.value D').val := by
  obtain ⟨e,t,d,q⟩ := index_pair (γ := D.gal) (δ := D'.gal)
    (at_field D i) (at_field D' i) D.onto D'.onto
  filter_upwards [sheets_uniform baseQ (g := fun j : D.Z ⧸ fieldGroup D i => j.out⁻¹)
    (g' := fun j => (t j)⁻¹) (fun j => by rw [map_inv,d,map_inv]) b] with p m s h
  refine reindex e t d q a ((projection s D).trans (projection s D').symm) (fun j => ?_)
  simpa only [sheetTable,Twisted.branch,inv_inv,pow_one] using congrFun (congrFun (m s h) j) 1

end CyclicLift
end ReturnComparison.Gaussian
