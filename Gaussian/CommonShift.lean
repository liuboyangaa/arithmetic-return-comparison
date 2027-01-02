import Gaussian.SharedMeasures
import Gaussian.InvertibleAction

noncomputable section
namespace ReturnComparison.Gaussian
namespace Common
open GaussianFoundations GaussianFoundations.Statement
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C]
  [Numbers C] [Rules C] {X Y : C}

variable {P : Type} (τ : Twists C P) (p : P)

def shift : Arithmetic.Shift (account C) where
  J := (τ.O p 1 : C)
  i := (τ.O p 1).arrow
  mono := inferInstance
  rank := by
    change rank ((τ.O p 1) : C) = 1
    have h := Serre.mono_value (τ.O p 1).arrow (r := rank) (fun _ s => Rules.rank_add s)
    rw [(τ.length p zero_lt_one).1,add_zero,Bridge.Spectator.unit.rank] at h
    exact h.symm
  negative := by
    change degree ((τ.O p 1) : C) < 0
    have h := Serre.mono_value (τ.O p 1).arrow (r := degree) (fun _ s => Rules.degree_add s)
    rw [(τ.length p zero_lt_one).2,Bridge.Spectator.unit.degree] at h
    linarith
  exact X h := by
    have := Rules.left_exact ((constant X).mpr h).1
    let i := (τ.O p 1).arrow
    have m : Mono (X ◁ i) := (tensorLeft X).map_mono i
    change Mono (i ▷ X)
    rw [← Iso.inv_hom_id_assoc (β_ X ((τ.O p 1) : C)) (i ▷ X),
      ← BraidedCategory.braiding_naturality_right]
    infer_instance
  degree X _ := Rules.degree_tensor X
    (Bridge.bundle_of_inj Rules.bundle_unit (Bridge.ev_unit_inj (τ.O p 1).arrow))

include τ p in
theorem towers (t : Tail C) : Nonempty (Arithmetic.Towers C) :=
  Arithmetic.source (shift τ p) (of_tail t) (half C)

end Common
end ReturnComparison.Gaussian
