import Gaussian.BlockEvaluation
import Gaussian.DiamondCuts

noncomputable section
namespace ReturnComparison.Gaussian
namespace Coherent
open GaussianFoundations GaussianFoundations.Converse GaussianFoundations.Lin.Sub
open CategoryTheory CategoryTheory.MonoidalCategory GaussianFoundations.Statement GaussianFoundations.Sheaf
variable {L : Lin} [World L] [Sheaves L]

theorem pair {b : Block} {U V : L.Sub Unit} {X Y : Subobject (BlockObj L)}
    (a : Neutral U) (d : Neutral V) (p : rk U = 1/2) (q : rk V = 1/2)
    (x : evaluate b X = sheaf U) (y : evaluate b Y = sheaf V) (k : U ⊓ V = ⊥) :
    Cuts.Complements ⊥ ⊤ X Y := by
  have g := rk_sup_add_inf U V
  rw [k,rk_bot,p,q] at g
  have h : U ⊔ V = ⊤ := by
    apply eq_of_le_of_rk_le le_top
    rw [rk_top,show Nat.card Unit = 1 by simp,Nat.cast_one]
    linarith
  constructor
  · apply eval_inj b
    rw [eval_inf,x,y,← sheaf_inf a.1 d.1,k,sheaf_bot,eval_bot]
  · apply eval_inj b
    rw [eval_sup,x,y,← sheaf_sup a d,h,sheaf_top,eval_top]

theorem block_diamond (L : Lin) [World L] [Sheaves L] :
    ∃ X Y Z : Subobject (BlockObj L), Cuts.Diamond ⊥ ⊤ X Y Z ∧
      ∀ W, W = X ∨ W = Y ∨ W = Z → rank (W : Obj L) = 1/2 ∧ degree (W : Obj L) = 0 := by
  obtain ⟨U,V,W,⟨a,_,p⟩,⟨d,_,q⟩,⟨e,_,r⟩,u,v,w⟩ :=
    Cuts.packed L (S := ∅) Set.countable_empty
  obtain ⟨S,c,l,m,n⟩ := Site.exists_large ((eventually_on U).and
    ((eventually_on V).and (eventually_on W)))
  obtain ⟨b,f⟩ := exists_block c
  obtain ⟨X,x⟩ := realizes (b := b) (lies_sheaf (On.mono l f))
  obtain ⟨Y,y⟩ := realizes (b := b) (lies_sheaf (On.mono m f))
  obtain ⟨Z,z⟩ := realizes (b := b) (lies_sheaf (On.mono n f))
  refine ⟨X,Y,Z,⟨pair a d p q x y u,pair a e p r x z v,pair d e q r y z w⟩,?_⟩
  rintro _ (rfl|rfl|rfl)
  · simpa only [p,a.2,neg_zero] using profile a.1 x
  · simpa only [q,d.2,neg_zero] using profile d.1 y
  · simpa only [r,e.2,neg_zero] using profile e.1 z

end Coherent
end ReturnComparison.Gaussian
