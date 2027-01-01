import Gaussian.PulledCharacters

/-! Coherence of the twists requires only that the comparison be over
the common Galois quotient. No assumptions on archimedean weights. -/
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
variable (a : ∀ x, D'.gal (e x) = D.gal x)
variable [Fintype (D.Z ⧸ fieldGroup D η)]

include a in
theorem rational_returns (k : Correspondence D η) (l : Correspondence D' η)
    (r : recording D η u = recording D' η u') :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ s : Test baseQ, s.p = p →
      ∀ i : D.Z ⧸ fieldGroup D η,
        extendZero u (Twisted.branch i (s.value D).val) =
          (extendZero u' ∘ e) (Twisted.branch i (e.symm (s.value D').val)) := by
  let g (i : D.Z ⧸ fieldGroup D η) := i.out⁻¹
  filter_upwards [sheets_match baseQ k l (g := g) (g' := fun i => e (g i))
    (fun _ => (a _).symm) r] with p b s t i
  have m := congrFun (congrFun (b s t) i) 1
  simpa only [sheetTable,Twisted.branch,comp_apply,g,pow_one,map_mul,map_inv,inv_inv,
    e.apply_symm_apply] using m

include a in
omit [Fintype (D.Z ⧸ fieldGroup D η)] in
theorem pulled_weight (s : Test baseQ) (ψ : GQ → ℂ)
    (i : D.Z ⧸ fieldGroup D η) :
    clipped (fieldGroup D η) (ψ ∘ galmap D) (Twisted.branch i (s.value D).val) =
    clipped (fieldGroup D η) (ψ ∘ galmap D) (Twisted.branch i (e.symm (s.value D').val)) := by
  have m : galmap D (e.symm (s.value D').val) = s.σ := by
    change D.gal _ = _
    rw [← a,e.apply_symm_apply,projection]
  have j : galmap D (s.value D).val = s.σ := projection s D
  simp only [clipped,at_field,comp_apply,Twisted.branch,map_mul,map_inv,m,j]

end Parameters
end ReturnComparison.Gaussian
