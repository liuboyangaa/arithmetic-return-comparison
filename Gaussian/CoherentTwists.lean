import Gaussian.ExactConvolution
import Gaussian.TwistedTowers

noncomputable section
namespace ReturnComparison.Gaussian
namespace Profile
open GaussianFoundations GaussianFoundations.Converse GaussianFoundations.Lin.Sub
open CategoryTheory CategoryTheory.MonoidalCategory GaussianFoundations.Statement GaussianFoundations.Sheaf
variable {L : Lin} [World L] [Sheaves L]
open Shape (Map)
variable {s t u : Shape} {E F : Obj L} {T : Grade}
open CategoryTheory.Limits
variable {I J V W K Z : Obj L}

theorem unit_weight (L : Lin) [World L] [Sheaves L] :
    rank (𝟙_ (Obj L)) = 1 := Bridge.Spectator.unit.rank

theorem invertible_weight (e : V ⊗ W ≅ 𝟙_ (Obj L)) : rank V = 1 := by
  have k : ¬ Grading.High (grading L) 1 (𝟙_ (Obj L)) :=
    Grading.low_unit (grading L) ((unit_weight L).trans_ne one_ne_zero)
  have b : 1 ≤ rank V := Grading.right_weight (grading L) k (Grading.iso _ e.symm)
  have c : 1 ≤ rank W := Grading.right_weight (grading L) k
    (Grading.iso _ (e.symm ≪≫ β_ V W))
  have h := Bridge.adds_iso rank e.hom
  rw [multiply,unit_weight] at h
  exact le_antisymm ((le_mul_of_one_le_right (Rules.rank_nonneg _) c).trans h.le) b

theorem no_small_ideal (e : V ⊗ W ≅ 𝟙_ (Obj L)) (i : K ⟶ V) [Mono i]
    (n : i ≠ 0) : rank K = 1 := by
  have t := β_ W V ≪≫ e
  have := Grading.right_mono t i
  have h := (ideal ((i ▷ W) ≫ e.hom) (by
    intro z
    exact Grading.right_nonzero t i n ((cancel_mono e.hom).mp (z.trans zero_comp.symm)))).2
  rwa [multiply,invertible_weight t,mul_one] at h

theorem invertible_bundle (e : V ⊗ W ≅ 𝟙_ (Obj L)) : IsBundle V := by
  intro T h
  have z : T.arrow = 0 := by
    by_contra n
    exact zero_ne_one (h.symm.trans (no_small_ideal e T.arrow n))
  rw [← T.mk_arrow,Subobject.mk_eq_bot_iff_zero]
  exact z

theorem detects (L : Lin) [World L] [Sheaves L] : Grading.Detects (grading L) := by
  intro I J V W K Z a b i mi n f mf p r
  change rank Z = 0 at r
  have k := no_small_ideal a i n
  have l := invertible_weight b
  have s := Bridge.bundle_of_inj (invertible_bundle a) (Bridge.ev_unit_inj i)
  have g := mono_strict f p (by rw [multiply,multiply,r,mul_zero,zero_mul])
  rw [Bridge.adds_iso degree (β_ (K ⊗ Z) I).hom,
    Rules.degree_tensor _ (invertible_bundle b),Rules.degree_tensor _ s] at g
  simp only [
    multiply,r,k,l,one_mul,zero_mul,mul_zero,add_zero] at g
  exact lt_irrefl _ g

end Profile
end ReturnComparison.Gaussian
