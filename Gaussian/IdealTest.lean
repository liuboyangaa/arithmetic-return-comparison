import Gaussian.CoherentUnit

noncomputable section
namespace ReturnComparison.Gaussian
namespace Profile
open GaussianFoundations GaussianFoundations.Converse GaussianFoundations.Lin.Sub
open CategoryTheory CategoryTheory.MonoidalCategory GaussianFoundations.Statement GaussianFoundations.Sheaf
variable {L : Lin} [World L] [Sheaves L]
open Shape (Map)
variable {s t u : Shape} {E F : Obj L} {T : Grade}
open CategoryTheory.Limits

/-- A nonzero subobject of the tensor unit has full rank. -/
theorem ideal (i : E ⟶ 𝟙_ (Obj L)) [Mono i] (n : i ≠ 0) :
    IsBundle E ∧ rank E = 1 := by
  refine ⟨Bridge.bundle_of_inj Rules.bundle_unit (Bridge.ev_unit_inj i),?_⟩
  have h := Coherent.tensor_rank (Subobject.mk i)
  rcases h with h|h
  · exact False.elim (n (Subobject.mk_eq_bot_iff_zero.mp (Rules.bundle_unit _ h)))
  exact (Bridge.adds_iso rank (Subobject.underlyingIso i).hom).symm.trans h

theorem mono_strict (f : E ⟶ F) [Mono f] (p : ¬ Epi f) (r : rank E = rank F) :
    degree E < degree F := by
  obtain ⟨Q,q,_,h⟩ := Bridge.exists_coker f
  have z : ¬ IsZero Q := by
    intro e
    exact p (Bridge.epi_iff.mpr (fun b =>
      (h b).mp (Bridge.element_eq_zero_of_isZero e _)))
  have hq : rank Q = 0 := by linarith [Bridge.adds rank h]
  linarith [Bridge.adds degree h,Rules.length_pos hq z]

/-- Categorical test. A proper injection witnessing that an ideal
still cuts down the object forces positive Gaussian rank. -/
theorem test (i : E ⟶ 𝟙_ (Obj L)) [Mono i] (n : i ≠ 0)
    (f : E ⊗ F ⟶ F) [Mono f] (p : ¬ Epi f) : 0 < rank F := by
  obtain ⟨b,r⟩ := ideal i n
  by_contra! u
  have e := le_antisymm u (Rules.rank_nonneg F)
  have a := mono_strict f p (by rw [Rules.rank_tensor F b,r,one_mul])
  rw [Rules.degree_tensor F b,r,e,one_mul,zero_mul,add_zero] at a
  exact lt_irrefl _ a

end Profile
end ReturnComparison.Gaussian
