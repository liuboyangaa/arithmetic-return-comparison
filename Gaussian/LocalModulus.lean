import Gaussian.CalibratedQuotients
import GaussianModel.SteinbergRankThree.Shimura.Ideles.LocalIdeles

/-! Compute the real modulus directly from AtPrime at the fixed
rational embedding, before any choice of clock. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Ideles
open QuaternionForms QuaternionForms.Weil QuaternionForms.Weil.Numbers
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate PlaceOf atPlace)
open GeneralLinearForms.Unique (Cpt)
open LocalLanglandsTheory NumberField Filter Topology Function
open scoped Classical
open Parameters Realization
variable {W : Candidate} {D : LocalLanglandsTheory.Datum}
  {Z : Type} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
  {F : Frames Z} {θ : Z →ₜ* W.W} {p : Nat.Primes}


theorem rational_place (F : Frames Z) (p : Nat.Primes) :
    PlaceOf ((F.emb p).toRingHom.comp baseQ) (placeQ p) := by
  obtain ⟨s,rfl,e,_⟩ := one_test F.datum p
  have b := shift_place (s.weil F.datum)
  rw [show shift F (s.choice F.datum) baseQ = baseQ from Subsingleton.elim ..,e] at b
  exact b

theorem positive_weight (h : W.IsWeil) (r : Linked F θ) (g : WeilGroup p × S3)
    (n : ℕ) (e : WeilGroup.deg g.1 = (n : ℤ)) :
    pos (weight h (θ (F.adic p g))) = (n : ℝ) * Real.log p := by
  let c := W.artin baseQ (θ (F.adic p g))
  obtain ⟨y,k,l⟩ := ((r.local_rule p).classes ℚ baseQ (placeQ p) n c
    (rational_place F p)).mp ⟨g,over_rat W _ baseQ,e,rfl⟩
  change pos c = _
  rw [k]
  change pos (Ideles.atFin (placeQ p) y : Class ℚ) = _
  rw [SteinbergRankThree.pos_atFin,l,Real.log_inv,Real.log_pow,neg_neg]

theorem finite_weight (h : W.IsWeil) (r : Linked F θ) (g : WeilGroup p × S3) :
    pos (weight h (θ (F.adic p g))) = (WeilGroup.deg g.1 : ℝ) * Real.log p := by
  by_cases e : 0 ≤ WeilGroup.deg g.1
  · have m := positive_weight h r g _ (Int.toNat_of_nonneg e).symm
    rwa [← Int.cast_natCast,Int.toNat_of_nonneg e] at m
  have w : WeilGroup.deg (g⁻¹).1 = -WeilGroup.deg g.1 := rfl
  have m := positive_weight h r g⁻¹ _ (w.trans (Int.toNat_of_nonneg (by omega)).symm)
  rw [map_inv,map_inv,map_inv,Ideles.pos_inv] at m
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_neg,neg_mul,neg_inj] at m
  exact m

end WeilDescent
end ReturnComparison.Gaussian
