import Gaussian.RankSerre

/-! Cancellation of an object with division endomorphisms, without
assuming a finite-length category or choosing indecomposable decompositions. -/

noncomputable section
namespace ReturnComparison.Gaussian
namespace Rigid
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CategoryTheory.Preadditive Arithmetic
universe u v u' v'
variable {C : Type u} [Category.{v} C] [Abelian C] {U V X Y Z : C}

def Division (U : C) : Prop := 𝟙 U ≠ 0 ∧ ∀ f : U ⟶ U, f ≠ 0 → IsIso f

theorem cut (a : Division U) (e : U ⊞ X ≅ U ⊞ Y) : Nonempty (X ≅ Y) := by
  by_cases p : biprod.inl ≫ e.hom ≫ biprod.fst = 0
  · let r := biprod.inr ≫ e.inv ≫ biprod.fst
    have t : biprod.inl ≫ e.hom ≫ biprod.snd ≫ r = 𝟙 U := by
      have b := congrArg (fun f => biprod.inl ≫ e.hom ≫ f ≫ e.inv ≫ biprod.fst)
        (biprod.total (X := U) (Y := Y))
      have q : biprod.inl ≫ e.hom ≫ biprod.fst ≫ biprod.inl ≫ e.inv ≫ biprod.fst = 0 := by
        simpa only [Category.assoc,zero_comp] using
          congrArg (fun f => f ≫ biprod.inl ≫ e.inv ≫ biprod.fst) p
      simpa only [add_comp,comp_add,Category.assoc,q,zero_add,Category.id_comp,e.hom_inv_id_assoc,
        biprod.inl_fst,r] using b
    let d := e ≪≫ Biprod.unipotentLower r
    have m : biprod.inl ≫ d.hom ≫ biprod.fst = 𝟙 U := by
      simp only [d,Iso.trans_hom,Biprod.unipotentLower_hom,Category.assoc,
        Biprod.ofComponents_fst,comp_add,Category.comp_id,p,t,zero_add]
    have : IsIso (biprod.inl ≫ d.hom ≫ biprod.fst) := by rw [m]; infer_instance
    exact ⟨Biprod.isoElim d⟩
  · have := a.2 _ p
    exact ⟨Biprod.isoElim e⟩

theorem through (a : Division U) (b : Division V)
    (p : ¬ Nonempty (U ≅ V)) (f : U ⟶ V) (g : V ⟶ U) : f ≫ g = 0 := by
  by_contra h
  have := a.2 _ h
  have k : g ≫ f ≠ 0 := by
    intro m
    apply a.1
    have r : (f ≫ g) ≫ (f ≫ g) = 0 := by rw [Category.assoc,← Category.assoc g,m,zero_comp,comp_zero]
    have j : f ≫ g = 0 := (cancel_epi (f ≫ g)).mp (r.trans comp_zero.symm)
    exact (h j).elim
  have := b.2 _ k
  have : Mono f := mono_of_mono f g
  have : Epi f := epi_of_epi g f
  have : IsIso f := isIso_of_mono_of_epi f
  exact p ⟨asIso f⟩

end Rigid
end ReturnComparison.Gaussian
