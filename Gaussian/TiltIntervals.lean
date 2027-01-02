import Gaussian.AtomlessCuts
import GaussianModel.Foundations.Slopes.TensorSlopes02

/-! One independent cut interpolates the degrees for every tilt at
once. Thus the obstruction from repeated raw self-intersection cannot
be interpreted as a failure of the independent product rule. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace Cuts
open GaussianFoundations GaussianFoundations.Lin.Sub
variable {L : Lin} [World L] {ι : Type} [Finite ι] {X Y : L.Sub ι}
    {Q : L.Sub Unit} {S : Set Site}

theorem degree (D : ι → L.Div) (l : X ≤ Y) (x : Bdl X) (y : Bdl Y)
    (a : On S X) (b : On S Y) (m : On Sᶜ Q) (p : Neutral Q) :
    deg D (sectionAt X Y Q) = deg D X + rk Q * (deg D Y - deg D X) := by
  have u := (World.slopes_tens D (0 : Unit → L.Div) a b m (On Sᶜ).top x y p.1 Bdl.top
    l le_top).1
  have z := deg_reindex (Equiv.prodPUnit ι) D (Bdl.sup
    (Bdl.tens x (Bdl.top (ι := Unit))) (Bdl.tens y p.1))
  have r : (fun i : ι × Unit => D ((Equiv.prodPUnit ι) i)) =
      (fun i => D i.1 + (0 : Unit → L.Div) i.2) := by ext; simp
  rw [reindex_sup,tens_unit,tens_unit,pow_top,inf_top_eq,r,u,
    deg_tens _ _ x Bdl.top ⟨S,a,(On _).top⟩,deg_tens _ _ y p.1 ⟨S,b,m⟩,
    deg_tens _ _ x p.1 ⟨S,a,m⟩] at z
  have e : deg (0 : Unit → L.Div) Q = 0 := by rw [deg_zero,p.2,neg_zero]
  simp only [e,deg_zero,ht_top,rk_top,show Nat.card Unit = 1 by simp,Nat.cast_one] at z
  unfold sectionAt
  linarith

theorem all_tilts (c : S.Countable) (L : Lin) [World L] :
    ∃ F : ℝ → L.Sub Unit, Monotone F ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ∀ (κ : Type) [Finite κ] (X Y : L.Sub κ), On S X → On S Y → Bdl X → Bdl Y → X ≤ Y →
      Bdl (sectionAt X Y (F t)) ∧ rk (sectionAt X Y (F t)) = rk X + t * (rk Y - rk X) ∧
      ∀ D, deg D (sectionAt X Y (F t)) = deg D X + t * (deg D Y - deg D X) := by
  obtain ⟨F,s,u⟩ := scale L c
  refine ⟨F,s.mono,?_⟩
  intro t a b κ _ X Y h k x y l
  obtain ⟨m,o⟩ := u t
  refine ⟨Bdl.sup x (Bdl.inf y (Bdl.pow m.1)),?_,fun D => ?_⟩
  · rw [sectionAt,rk_sup_inf_pow (Q := F t) ⟨S,k,o⟩ ⟨S,h,o⟩ l,s.rk_eq a b]
  · rw [degree D l x y h k o m,s.rk_eq a b]

end Cuts
end ReturnComparison.Gaussian
