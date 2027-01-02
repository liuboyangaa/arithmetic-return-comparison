import Gaussian.CyclicInduction


noncomputable section
namespace ReturnComparison.Gaussian
namespace CyclicLift
open GeneralLinearForms.Unique GaussianFoundations NumberField Function LocalLanglandsTheory Filter
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open Parameters Spectrum WeilDescent WeilDescent.Native
open ModelCorollaries.Statement (Rep)
open scoped Classical
variable {W : Candidate} {D D' : LocalLanglandsTheory.Datum} {A B : Cpt}
  (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
  {φ : D.Z →ₜ* W.W} {n d : ℕ}
  {G : Type} [Group G] [TopologicalSpace G]


def root_det (ρ : Rep (RationalGroup D) n) : positive Time :=
  detCharacter (ρ.comp ((baseTick S).comp (divide n)))

theorem tick_scalar (ρ : Rep (RationalGroup D) n) (a : Atom (of_rep ρ)) (t : Time) :
    (ρ (baseTick S t)).val = (root_det S ρ).val t • 1 := by
  obtain ⟨h,c,e⟩ := atom_schur ρ a _ (base_central S (divide n t))
  have b : ρ (baseTick S t) = ρ (baseTick S (divide n t)) ^ n := by
    rw [← map_pow,← map_pow,divided h]
  change (ρ (baseTick S t)).val = (ρ (baseTick S (divide n t))).val.det • 1
  rw [b]
  change (ρ (baseTick S (divide n t))).val ^ n = _
  rw [e,Matrix.det_smul,Matrix.det_one,Fintype.card_fin,mul_one,
    smul_pow,one_pow]

theorem time_split (ρ : Rep (RationalGroup D) n) (a : Atom (of_rep ρ)) :
    of_rep ρ = pullChar (baseTime S) (root_det S ρ) *
      pullChar (basePart S) (of_rep (ρ.comp (baseSection S))) := by
  apply Subtype.ext
  funext x
  change (ρ x).val.trace = (root_det S ρ).val (S.f x.val).1 *
    (ρ (baseSection S (basePart S x))).val.trace
  conv_lhs => rw [← base_split S x,map_mul,Submonoid.coe_mul,tick_scalar S ρ a]
  rw [smul_mul_assoc,one_mul,Matrix.trace_smul,smul_eq_mul]

end CyclicLift
end ReturnComparison.Gaussian
