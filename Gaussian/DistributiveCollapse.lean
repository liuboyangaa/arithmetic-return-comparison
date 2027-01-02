import Gaussian.DiamondCuts

/-! A comparison may forget the rank, every degree and almost all
incidences. Even preserving just complementary pairs at the midpoint
prevents a nontrivial distributive image. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace Cuts
open GaussianFoundations GaussianFoundations.Lin.Sub
variable {L : Lin} [World L] {ι : Type} [Finite ι] {X Y : L.Sub ι}
    {Q : L.Sub Unit} {S : Set Site}


def Balanced (X Y a : L.Sub ι) : Prop :=
  rk a = (rk X + rk Y)/2 ∧ (Bdl X → Bdl Y →
    Bdl a ∧ ∀ D, deg D a = (deg D X + deg D Y)/2)

variable {α : Type*}

def Carries [Lattice α] (X Y : L.Sub ι) (x y : α) (f : L.Sub ι → α) : Prop :=
  ∀ a b, Balanced X Y a → Balanced X Y b → Complements X Y a b →
    Complements x y (f a) (f b)

theorem image_diamond [Lattice α] {x y : α} {f : L.Sub ι → α}
    (l : X ≤ Y) (h : Carries X Y x y f) : ∃ a b c, Diamond x y a b c := by
  obtain ⟨a,b,c,⟨ab,ac,bc⟩,g⟩ := diamond l
  have u := g a (.inl rfl)
  have v := g b (.inr (.inl rfl))
  have w := g c (.inr (.inr rfl))
  exact ⟨_,_,_,h a b u v ab,h a c u w ac,h b c v w bc⟩

theorem collapse [DistribLattice α] {x y : α} {f : L.Sub ι → α}
    (l : X ≤ Y) (h : Carries X Y x y f) : x = y := by
  obtain ⟨a,b,c,⟨p,q⟩,⟨r,s⟩,⟨t,u⟩⟩ := image_diamond l h
  have e : a = x := calc
    a = a ⊓ (a ⊔ b) := (inf_sup_self).symm
    _ = x := by rw [q,← u,inf_sup_left,p,r,sup_idem]
  have g : b = x := calc
    b = b ⊓ (b ⊔ c) := (inf_sup_self).symm
    _ = x := by rw [u,← s,inf_sup_left,inf_comm b a,p,t,sup_idem]
  rw [e,g,sup_idem] at q
  exact q

theorem no_simple [Lattice α] [BoundedOrder α] [IsSimpleOrder α]
    (l : X ≤ Y) (f : L.Sub ι → α) : ¬ Carries X Y ⊥ ⊤ f := by
  intro h
  obtain ⟨a,b,c,⟨p,q⟩,⟨r,s⟩,⟨t,u⟩⟩ := image_diamond l h
  rcases eq_bot_or_eq_top a with j|j
  · rw [j,bot_sup_eq] at q s
    rw [q,s,inf_idem] at t
    exact top_ne_bot t
  · rw [j,top_inf_eq] at p r
    rw [p,r,sup_idem] at u
    exact bot_ne_top u

end Cuts
end ReturnComparison.Gaussian
