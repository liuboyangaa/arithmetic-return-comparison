import Gaussian.OpenComponent

/-! Passing from local innerness to a coboundary. All central
character computations take place on the actual compact group. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace OpenGroups
open GeneralLinearForms.Unique GaussianFoundations Subgroup Function
open scoped Classical Topology

variable {G Γ : Cpt}

theorem straighten {A : Subgroup G} [A.Normal] {X : Subgroup (CircleCharacters A)}
    (t : LocallyTrivialCocycleTrivial) (v : Good X) (n : ann X = ⊥)
    (a : G →* G) (m : ∀ g, a g * g⁻¹ ∈ A) (s : ∀ x ∈ G0 G, a x = x)
    (q : ∀ g, ∃ y ∈ G0 G, a g = y*g*y⁻¹) :
    ∃ b ∈ A, ∀ g, a g = b⁻¹*g*b := by
  let z (g : G) : A := ⟨a g * g⁻¹,m g⟩
  have k (g h : G) (χ : CircleCharacters A) :
      χ (z (g*h)) = χ (z g) * act g⁻¹ χ (z h) := by
    have r : z (g*h) = z g * MulAut.conjNormal g (z h) := by
      apply Subtype.ext
      change a (g*h) * (g*h)⁻¹ = a g * g⁻¹ * (g * (a h * h⁻¹) * g⁻¹)
      rw [map_mul]
      group
    rw [r,map_mul,act,inv_inv]
    rfl
  have j (g x : G) (i : x ∈ G0 G) :
      ∃ y ∈ G0 G, z g * (g*x) * (y*(g*x)*y⁻¹)⁻¹ ∈ ann X := by
    obtain ⟨y,l,e⟩ := q (g*x)
    refine ⟨y,l,?_⟩
    rw [n, mem_bot, ← e, map_mul,s _ i]
    change a g * g⁻¹ * (g*x) * (a g*x)⁻¹ = 1
    group
  obtain ⟨b,r,l⟩ := t G A X z v (fun g h χ _ => k g h χ) j
  refine ⟨b,r,fun g => ?_⟩
  have e := l g
  rw [n, mem_bot, mul_inv_eq_one] at e
  change b * (a g * g⁻¹ * g) * b⁻¹ = g at e
  rw [inv_mul_cancel_right] at e
  calc a g = b⁻¹ * (b * a g * b⁻¹) * b := by group
       _ = b⁻¹ * g * b := by rw [e]

end OpenGroups

end ReturnComparison.Gaussian
