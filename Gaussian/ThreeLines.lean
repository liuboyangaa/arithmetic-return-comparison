import Gaussian.TiltIntervals

/-! Three independent-of-sites lines before packing into a single
Gaussian coordinate. Any two span the plane and intersect trivially. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace Cuts
open GaussianFoundations GaussianFoundations.Lin.Sub
variable {L : Lin} [World L] {ι : Type} [Finite ι] {X Y : L.Sub ι}
    {Q : L.Sub Unit} {S : Set Site}

abbrev Plane (L : Lin) := L.Sub (Unit ⊕ Unit)

def horizontal (L : Lin) : Plane L := (⊤ : L.Sub Unit).prod ⊥
def vertical (L : Lin) : Plane L := (⊥ : L.Sub Unit).prod ⊤
def diagonal (L : Lin) : Plane L := (⊤ : L.Sub Unit).map (.pair 1 1)

theorem diagonal_rank (L : Lin) [World L] : rk (diagonal L) = 1 := by
  unfold diagonal
  rw [rk_map_eq]
  · simp
  · intro x _ h
    simpa using congrArg (fun y : Unit ⊕ Unit → L.M => y ∘ Sum.inl) h

theorem axes (L : Lin) [World L] : horizontal L ⊓ vertical L = ⊥ := by
  apply bot_unique
  intro x m
  obtain ⟨a,b⟩ := mem_inf.mp m
  have l := mem_bot.mp (mem_prod.mp b).1
  have r := mem_bot.mp (mem_prod.mp a).2
  apply mem_bot.mpr
  funext u
  cases u with
  | inl i => exact congrFun l i
  | inr i => exact congrFun r i

omit [World L] in
theorem diag_eq (x : Unit ⊕ Unit → L.M) (l : x ∈ diagonal L) :
    (fun i => x (Sum.inl i)) = fun i => x (Sum.inr i) := by
  obtain ⟨y,_,rfl⟩ := mem_map.mp l
  simp

theorem first_diag (L : Lin) [World L] : horizontal L ⊓ diagonal L = ⊥ := by
  apply bot_unique
  intro x m
  obtain ⟨a,b⟩ := mem_inf.mp m
  have r := mem_bot.mp (mem_prod.mp a).2
  exact axes L ▸ (show x ∈ horizontal L ⊓ vertical L from
    mem_inf.mpr ⟨a,mem_prod.mpr ⟨mem_bot.mpr ((diag_eq x b).trans r),mem_top⟩⟩)

theorem second_diag (L : Lin) [World L] : vertical L ⊓ diagonal L = ⊥ := by
  apply bot_unique
  intro x m
  obtain ⟨a,b⟩ := mem_inf.mp m
  have r := mem_bot.mp (mem_prod.mp a).1
  exact axes L ▸ (show x ∈ horizontal L ⊓ vertical L from
    mem_inf.mpr ⟨mem_prod.mpr ⟨mem_top,mem_bot.mpr ((diag_eq x b).symm.trans r)⟩,a⟩)

end Cuts
end ReturnComparison.Gaussian
