import Gaussian.PackedLines

/-! A diamond in every Gaussian interval. Each of its three middle
terms has the same midpoint degree for all tilts simultaneously. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace Cuts
open GaussianFoundations GaussianFoundations.Lin.Sub
variable {L : Lin} [World L] {ι : Type} [Finite ι] {X Y : L.Sub ι}
    {Q : L.Sub Unit} {S : Set Site}

def Complements {α : Type*} [Lattice α] (x y a b : α) : Prop :=
  a ⊓ b = x ∧ a ⊔ b = y

def Diamond {α : Type*} [Lattice α] (x y a b c : α) : Prop :=
  Complements x y a b ∧ Complements x y a c ∧ Complements x y b c

theorem complement {U V : L.Sub Unit}
    (l : X ≤ Y) (x : On S X) (y : On S Y)
    (u : On Sᶜ U) (v : On Sᶜ V) (a : rk U = 1/2) (b : rk V = 1/2)
    (m : U ⊓ V = ⊥) :
    Complements X Y (sectionAt X Y U) (sectionAt X Y V) := by
  have r : U ⊔ V = ⊤ := by
    apply eq_of_le_of_rk_le le_top
    have k := rk_sup_add_inf U V
    rw [a,b,m,rk_bot] at k
    rw [rk_top]
    norm_num at k ⊢
    linarith
  have f : sectionAt X Y U ⊔ sectionAt X Y V = Y := by
    unfold sectionAt
    rw [sup_sup_sup_comm,sup_idem,← inf_pow_sup (X := Y) (Q := U) (Q' := V) ⟨S,y,u⟩ ⟨S,y,v⟩,
      r,pow_top,inf_top_eq,sup_eq_right.mpr l]
  refine ⟨(eq_of_le_of_rk_le (le_inf (show X ≤ sectionAt X Y U from le_sup_left)
    (show X ≤ sectionAt X Y V from le_sup_left)) ?_).symm,f⟩
  have k := rk_sup_add_inf (sectionAt X Y U) (sectionAt X Y V)
  rw [f,sectionAt,sectionAt,rk_sup_inf_pow (Q := U) ⟨S,y,u⟩ ⟨S,x,u⟩ l,
    rk_sup_inf_pow (Q := V) ⟨S,y,v⟩ ⟨S,x,v⟩ l,a,b] at k
  unfold sectionAt
  linarith

theorem diamond (l : X ≤ Y) :
    ∃ a b c, Diamond X Y a b c ∧
      ∀ Z, Z = a ∨ Z = b ∨ Z = c →
        rk Z = (rk X + rk Y)/2 ∧ (Bdl X → Bdl Y →
          Bdl Z ∧ ∀ D, deg D Z = (deg D X + deg D Y)/2) := by
  obtain ⟨S,s,x,y⟩ := Site.exists_large ((eventually_on X).and (eventually_on Y))
  obtain ⟨U,V,W,p,q,r,a,b,c⟩ := packed L s
  have j {T : L.Sub Unit} (d : Neutral T ∧ On Sᶜ T ∧ rk T = 1/2) :
      rk (sectionAt X Y T) = (rk X + rk Y)/2 ∧ (Bdl X → Bdl Y →
      Bdl (sectionAt X Y T) ∧ ∀ D, deg D (sectionAt X Y T) = (deg D X + deg D Y)/2) := by
    obtain ⟨h,o,g⟩ := d
    constructor
    · rw [sectionAt,rk_sup_inf_pow (Q := T) ⟨S,y,o⟩ ⟨S,x,o⟩ l,g]
      ring
    · intro n m
      refine ⟨Bdl.sup n (Bdl.inf m (Bdl.pow h.1)),fun D => ?_⟩
      rw [degree D l n m x y o h,g]
      ring
  refine ⟨_,_,_,⟨complement l x y p.2.1 q.2.1 p.2.2 q.2.2 a,
    complement l x y p.2.1 r.2.1 p.2.2 r.2.2 b,complement l x y q.2.1 r.2.1 q.2.2 r.2.2 c⟩,?_⟩
  rintro _ (rfl|rfl|rfl)
  · exact j p
  · exact j q
  · exact j r

end Cuts
end ReturnComparison.Gaussian
