import Gaussian.SameTables
import Gaussian.WreathRigidity

noncomputable section
namespace ReturnComparison.Gaussian
namespace WreathRigidity
open GeneralLinearForms.Unique GaussianFoundations Function
open GaussianFoundations.Motives (GalQ)

theorem markers {Γ : Cpt} (w : Wreath Γ) : HasMarkers Γ := by
  intro V
  have j : IsOpenNormal V.toSubgroup := ⟨V.isNormal',V.isOpen'⟩
  obtain ⟨c,_,k,r⟩ := GenericP.wreath (Γ := Γ) w j j le_rfl (show Nat.Prime 5 by decide)
  obtain ⟨x,u,v⟩ := r (spot 1)
  exact ⟨c,fun b => GenericP.c_ker k b,fun b => GenericP.c_conj k b,
    x,(QuotientGroup.eq_one_iff x).mpr u,v⟩

theorem galois_markers : HasMarkers GalQ :=
  markers (Γ := { G := GalQ }) (s_kummer s_value)

theorem rational {A : Type} [Group A] {f g : A →* GalQ}
    (a : Surjective f) (e : ∀ x, IsConj (f x) (g x)) :
    ∃ y : GalQ, ∀ x, y * f x * y⁻¹ = g x :=
  simultaneous galois_markers a e

end WreathRigidity
end ReturnComparison.Gaussian
