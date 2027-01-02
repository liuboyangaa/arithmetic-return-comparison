import Gaussian.NeutralLowerBound

noncomputable section
namespace ReturnComparison.Gaussian
namespace Profile
open GaussianFoundations GaussianFoundations.Converse GaussianFoundations.Lin.Sub
open CategoryTheory CategoryTheory.MonoidalCategory GaussianFoundations.Statement GaussianFoundations.Sheaf
variable {L : Lin} [World L] [Sheaves L]
open Shape (Map)
variable {s t u : Shape} {E F : Obj L} {T : Grade}
open CategoryTheory.Limits
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
  {A : Factor.Closure C} (V : Factor.Place A)
  (G : C ⥤ Obj L) [G.Faithful] [G.PreservesMonomorphisms] [G.PreservesZeroMorphisms]
  (unit : G.obj (𝟙_ C) ≅ 𝟙_ (Obj L))
  (mul : ∀ X Y, G.obj (X ⊗ Y) ≅ G.obj X ⊗ G.obj Y)

include V G unit mul in
theorem upper_bound {H : C} (h : A.neutral H) (r : A.rank H = 1) :
    rank (G.obj H) ≤ 1 := by
  by_contra! g
  obtain ⟨P,d,p⟩ := A.sequence (fun _ => H) (fun _ => ⟨h,r⟩)
  let a : ℕ → ℝ := fun j => rank (G.obj (P j))
  have b (j : ℕ) : 1 ≤ a j :=
    neutral_bound V G unit mul (d j).1 (by rw [(d j).2]; exact zero_lt_one)
  have step (j : ℕ) : rank (G.obj H) * a (j+1) ≤ a j := by
    obtain ⟨i⟩ := p j
    have t : G.obj (P j) ≅ G.obj H ⊗ G.obj (P (j+1)) := G.mapIso i ≪≫ mul _ _
    dsimp only [a]
    rw [Bridge.adds_iso rank t.hom]
    exact tensor_lower _ _
  have z (j : ℕ) : j * (rank (G.obj H) - 1) + a j ≤ a 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ]
      nlinarith [b (j+1), step j]
  obtain ⟨j,k⟩ := exists_nat_gt (a 0 / (rank (G.obj H) - 1))
  exact (not_lt_of_ge (show j * (rank (G.obj H) - 1) ≤ a 0 by linarith [b j,z j]))
    ((div_lt_iff₀ (sub_pos.mpr g)).mp k)

include V G unit mul in
theorem no_embedding (d : Factor.HasDoubles A) : False := by
  obtain ⟨X,h,r⟩ := A.grades (1/2) (by norm_num)
  obtain ⟨w,z⟩ := d X h r
  have l := neutral_bound V G unit mul h (by rw [r];norm_num)
  have t := upper_bound V G unit mul w (by rw [z,r];norm_num)
  have k := double_bound (G.map (biprod.inl : X ⟶ X ⊞ X))
    (G.map biprod.inr) (G.map biprod.snd)
    (by rw [← G.map_comp,biprod.inl_snd,G.map_zero])
    (by rw [← G.map_comp,biprod.inr_snd,G.map_id])
  linarith

end Profile
end ReturnComparison.Gaussian
