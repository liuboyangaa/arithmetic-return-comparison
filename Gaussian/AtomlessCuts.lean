import GaussianModel.Foundations.Sites.Main
import GaussianModel.Foundations.Slopes.Height

/-! The same increasing family of independent cuts subdivides every
interval supported on a fixed countable collection of sites. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace Cuts
open GaussianFoundations GaussianFoundations.Lin.Sub
variable {L : Lin} [World L] {ι : Type} [Finite ι] {X Y : L.Sub ι}
    {Q : L.Sub Unit} {S : Set Site}

def sectionAt (X Y : L.Sub ι) (Q : L.Sub Unit) : L.Sub ι := X ⊔ Y ⊓ Q.pow ι

theorem scale (L : Lin) [World L] (c : S.Countable) :
    ∃ F : ℝ → L.Sub Unit, IsScale F ∧ ∀ t, Neutral (F t) ∧ On Sᶜ (F t) := by
  have p : (Neutral : Class L).Ample :=
    ⟨⟨closed_neutral,fun g _ => (neutral_perm g).mpr⟩,World.exists_packing⟩
  obtain ⟨F,a,n,T,_,d,o⟩ := p.exists_scale c
  exact ⟨F,a,fun t => ⟨n _,On.compl (o t) d⟩⟩

theorem interpolate (l : X ≤ Y) :
    ∃ f : ℝ → L.Sub ι, Monotone f ∧ (∀ t, X ≤ f t ∧ f t ≤ Y) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → rk (f t) = rk X + t * (rk Y - rk X) := by
  obtain ⟨S,c,h,k⟩ := Site.exists_large ((eventually_on X).and (eventually_on Y))
  obtain ⟨F,a,b⟩ := scale L c
  refine ⟨fun t => sectionAt X Y (F t),fun x y e => sup_le_sup_left
    (inf_le_inf_left _ (pow_mono (a.mono e))) _,
    fun _ => ⟨le_sup_left,sup_le l inf_le_left⟩,fun t e u => ?_⟩
  change rk (X ⊔ Y ⊓ (F t).pow ι) = _
  rw [rk_sup_inf_pow (Q := F t) ⟨S,k,(b t).2⟩ ⟨S,h,(b t).2⟩ l,a.rk_eq e u]

theorem between (l : X < Y) : ∃ Z, X < Z ∧ Z < Y := by
  obtain ⟨f,_,k,m⟩ := interpolate l.le
  have w := m (1/2) (by norm_num) (by norm_num)
  have q := rk_strictMono l
  exact ⟨_,lt_of_le_of_ne (k (1/2)).1 (fun e => by rw [← e] at w;linarith),
    lt_of_le_of_ne (k (1/2)).2 (fun e => by rw [e] at w;linarith)⟩

end Cuts
end ReturnComparison.Gaussian
