import Gaussian.FiniteCharacters
import Gaussian.LambdaCompatibility

/-! Cofinite matching of arbitrary powers detects determinants.
Multiplicity and degree are included in the power data. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GeneralLinearForms.Unique GaussianFoundations NumberField Function LocalLanglandsTheory Filter
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open Parameters Spectrum
open ModelCorollaries.Statement (Rep)
open scoped Classical
variable {W : Candidate} {D D' : LocalLanglandsTheory.Datum} {A B : Cpt}
  (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
  {φ : D.Z →ₜ* W.W} {n d : ℕ}
  {G : Type} [Group G] [TopologicalSpace G]

def detCharacter (ρ : Rep G n) : positive G := by
  refine ⟨fun x => (ρ x).val.det,1,Automorphic.isChar_one_iff.mpr ⟨?_,?_,?_⟩⟩
  · exact ρ.continuous.subtype_val.matrix_det
  · exact fun x => CStarRing.norm_of_mem_unitary (E := ℂ)
      (Matrix.det_of_mem_unitary (α := ℂ) (ρ x).property)
  · intro a b
    simp

theorem det_weights (ρ : Rep G n) (x : G) :
    (detCharacter ρ).val x = (weights (of_rep ρ) x).prod := by
  change (ρ x).val.det = _
  rw [Matrix.det_eq_prod_roots_charpoly]
  apply congrArg Multiset.prod
  apply GaussianFoundations.Motives.Arithmetic.eq_of_power_sums
  intro j
  exact (LanglandsGroupTheory.Forms.trace_pow ((Submonoid.subtype _).comp ρ.toMonoidHom)
    x j).symm.trans (trace_weights (of_rep ρ) x j)

theorem det_match {e : Matching D D' baseQ} (l : Correspondence D' baseQ)
    (a : Parameters.Preserves e) (ρ : Rep (fieldGroup D baseQ) n) (τ : Rep (fieldGroup D' baseQ) d)
    (b : e (of_rep ρ) = of_rep τ) :
    e (detCharacter ρ) = detCharacter τ := by
  apply recording_injective l
  rw [a _,recordings_eq]
  have u := (a (of_rep ρ)).symm
  rw [b] at u
  filter_upwards [weights_match u] with p k s v
  rw [det_weights,det_weights,k s v]

end WeilDescent
end ReturnComparison.Gaussian
