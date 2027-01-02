import Gaussian.CoherentTwists
import Gaussian.StrictObstruction

noncomputable section
namespace ReturnComparison.Gaussian
namespace Profile
open GaussianFoundations GaussianFoundations.Converse GaussianFoundations.Lin.Sub
open CategoryTheory CategoryTheory.MonoidalCategory GaussianFoundations.Statement GaussianFoundations.Sheaf
variable {L : Lin} [World L] [Sheaves L]
open Shape (Map)
variable {s t u : Shape} {E F : Obj L} {T : Grade}
open CategoryTheory.Limits
open Arithmetic Grading

/-- Any nonzero torsion interval produces two bundles of the same
rank with a strict inclusion, regardless of the set of places. -/
theorem presentation (Q : Obj L) (n : 𝟙 Q ≠ 0) (k : rank Q = 0) :
    ∃ X Y : Obj L, IsBundle X ∧ IsBundle Y ∧ rank X = rank Y ∧ Strict X Y := by
  let X : Obj L := ⟨Q.shape,⊥,Q.bot,bot_le⟩
  let Y : Obj L := ⟨Q.shape,⊥,Q.top,bot_le⟩
  let i : X ⟶ Y := incl (a := bot_le) (b := bot_le) le_rfl Q.le
  refine ⟨X,Y,bundle_iff.mpr (saturated_bot _),bundle_iff.mpr (saturated_bot _),?_,i,?_,?_⟩
  · rw [rank_def,sub_eq_zero] at k
    change rnk.size Q.bot - rnk.size (⊥ : Fam L Q.shape) =
      rnk.size Q.top - rnk.size (⊥ : Fam L Q.shape)
    rw [k]
  · apply GaussianFoundations.Converse.mono_iff.mpr
    exact (ker_incl ..).le.trans inf_le_right
  · intro e
    have v := GaussianFoundations.Converse.epi_iff.mp e
    change Q.top ≤ range (incl (a := bot_le) (b := bot_le) le_rfl Q.le) at v
    rw [range_incl,sup_bot_eq] at v
    exact n (eq_zero_iff.mpr ((range_le _).trans v))

theorem twisted_size {Q X U : Obj L} (n : rank Q = 0) (b : IsBundle X)
    (t : Twist U (Q ⊗ X)) : rank U = 0 ∧ degree U = rank X * degree Q := by
  obtain ⟨I,J,⟨u⟩,⟨j⟩⟩ := t
  have a := (u ≪≫ β_ (Q ⊗ X) I) ≪≫ (Iso.refl I ⊗ᵢ β_ Q X)
  rw [Bridge.adds_iso rank a.hom,Bridge.adds_iso degree a.hom,
    Rules.degree_tensor _ (invertible_bundle j.symm),Rules.degree_tensor _ b]
  simp only [multiply,invertible_weight j.symm,n,mul_zero,zero_mul,one_mul,add_zero,and_self]

theorem detects_strict (L : Lin) [World L] [Sheaves L] :
    DetectsStrict (grading L) := by
  intro Q n k
  obtain ⟨X,Y,b,c,r,h⟩ := presentation Q n k
  refine ⟨X,Y,h,?_⟩
  intro U V a e p
  obtain ⟨f,m,z⟩ := p
  obtain ⟨x,d⟩ := twisted_size k b a
  obtain ⟨y,j⟩ := twisted_size k c e
  have l := mono_strict f z (x.trans y.symm)
  rw [d,j,r] at l
  exact lt_irrefl _ l

end Profile
end ReturnComparison.Gaussian
