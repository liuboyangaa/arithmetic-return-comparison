import Gaussian.TimeCharacter
import Gaussian.TableQuotients

/-! Compact characters over the rational field have finite order.
Only a one-way map to the Weil group is involved. -/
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

def FiniteCharacters (A : Cpt) : Prop :=
  ∀ η : A →ₜ* Circle, ∃ n : ℕ, n ≠ 0 ∧ ∀ x, η x ^ n = 1

include S in
theorem finite_characters (h : W.IsWeil) (t : ∀ z, W.gal (φ z) = D.gal z)
    (q : Surjective φ) (p : IsProperMap φ) (k : KilledBelow D φ) :
    FiniteCharacters A := by
  intro η
  have j : ∀ z, φ z ∈ W.sub baseQ ↔ (S.f z).2 ∈ (⊤ : Subgroup A) :=
    fun z => iff_of_true (over_rat W _ baseQ) (Subgroup.mem_top _)
  obtain ⟨χ,l⟩ := rank_one_descent S h t q p k
    (show IsOpen ((⊤ : Subgroup A) : Set A) from isOpen_univ) j (η.comp (incl _))
  obtain ⟨n,b,u⟩ := bounded_order χ
  refine ⟨n,b,fun x => ?_⟩
  have w : χ (W.artin baseQ (φ (sec S x))) = η x :=
    l _ ⟨x,Subgroup.mem_top x⟩ (by rw [sec_val])
  rw [← w]
  exact u _ (compact_weight h (φ.comp (sec S)) x)

theorem det_circle (ρ : Rep G n) :
    ∃ η : G →ₜ* Circle, ∀ x, (η x : ℂ) = (ρ x).val.det := by
  let f (x : G) : Circle := ⟨(ρ x).val.det,
    mem_sphere_zero_iff_norm.mpr
      (CStarRing.norm_of_mem_unitary (E := ℂ)
        (Matrix.det_of_mem_unitary (α := ℂ) (ρ x).property))⟩
  have e (x y) : f (x*y) = f x * f y :=
    Circle.ext (by rw [Circle.coe_mul];simp [f])
  exact ⟨⟨MonoidHom.mk' f e,((ρ.continuous.subtype_val).matrix_det).subtype_mk _⟩,fun _ => rfl⟩

theorem det_torsion (a : FiniteCharacters A) (ρ : Rep A n) :
    ∃ l : ℕ, l ≠ 0 ∧ ∀ x, (ρ x).val.det ^ l = 1 := by
  obtain ⟨η,r⟩ := det_circle ρ
  obtain ⟨l,m,f⟩ := a η
  refine ⟨l,m,fun x => ?_⟩
  rw [← r,← Circle.coe_pow,f,Circle.coe_one]

end WeilDescent
end ReturnComparison.Gaussian
