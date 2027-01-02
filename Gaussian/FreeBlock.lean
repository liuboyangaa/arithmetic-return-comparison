import Gaussian.PairedRestriction
import Gaussian.GaussianPresentation

noncomputable section
namespace ReturnComparison.Gaussian
namespace Window
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits Counted
open GaussianFoundations GaussianFoundations.Converse GaussianFoundations.Sheaf GaussianFoundations.Lin.Sub
variable (L : Lin) [World L]

theorem product_free (s t : Shape) :
    free L s ⊗ free L t = free L (.prod s t) := by
  have q : (⊤ : Fam L s).prod (⊤ : Fam L t) = ⊤ := by
    apply top_unique
    intro z _
    simp only [Fam.mem_prod,Fam.fib_top,top_product,mem_right]
    intro _ _ _
    exact mem_top
  change (free L s).tensor (free L t) = _
  simp [Obj.tensor,free,q]

theorem sum_inclusion (s t : Shape) :
    ∃ i : free L (.sum s t) ⟶ free L s ⊞ free L t, Mono i := by
  obtain ⟨p,hp⟩ := exists_select (E := free L (.sum s t)) (F := free L s)
    .inl le_top ((Fam.gc _).l_le bot_le)
  obtain ⟨q,hq⟩ := exists_select (E := free L (.sum s t)) (F := free L t)
    .inr le_top ((Fam.gc _).l_le bot_le)
  refine ⟨biprod.lift p q,Preadditive.mono_of_cancel_zero _ ?_⟩
  intro Z g e
  have a : g ≫ p = 0 := by
    simpa using congrArg (fun f => f ≫ biprod.fst) e
  have b : g ≫ q = 0 := by
    simpa using congrArg (fun f => f ≫ biprod.snd) e
  apply GaussianFoundations.Converse.eq_zero_iff.mpr
  intro z h
  have k := (Arrow.ker_iff p (hp z (range_le g h))).mp
    (GaussianFoundations.Converse.comp_eq_zero.mp a h)
  have j := (Arrow.ker_iff q (hq z (range_le g h))).mp
    (GaussianFoundations.Converse.comp_eq_zero.mp b h)
  have l := eq_zero_of_pull z (by simpa [free] using k) (by simpa [free] using j)
  simpa [free] using l

theorem block_generates (R : ObjectProperty (Obj L)) [R.IsMonoidal]
    [R.IsClosedUnderSubobjects] [R.IsClosedUnderQuotients] [R.IsClosedUnderBinaryProducts]
    (b : R (free L .block)) : R = ⊤ := by
  have h (s : Shape) : R (free L s) := by
    induction s with
    | unit => exact R.prop_unit
    | block => exact b
    | prod s t i j =>
      rw [← product_free]
      exact ObjectProperty.prop_tensor i j
    | sum s t i j =>
      obtain ⟨k,_⟩ := sum_inclusion L s t
      exact R.prop_of_mono k (R.prop_of_iso (biprod.isoProd _ _).symm (R.prop_prod _ _ i j))
  apply top_unique
  intro X _
  obtain ⟨W,i,p,m,e⟩ := presentation L X
  exact R.prop_of_epi p (R.prop_of_mono i (h _))

end Window
end ReturnComparison.Gaussian
