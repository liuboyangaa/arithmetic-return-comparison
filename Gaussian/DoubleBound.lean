import Gaussian.IdealTest

noncomputable section
namespace ReturnComparison.Gaussian
namespace Profile
open GaussianFoundations GaussianFoundations.Converse GaussianFoundations.Lin.Sub
open CategoryTheory CategoryTheory.MonoidalCategory GaussianFoundations.Statement GaussianFoundations.Sheaf
variable {L : Lin} [World L] [Sheaves L]
open Shape (Map)
variable {s t u : Shape} {E F : Obj L} {T : Grade}
open CategoryTheory.Limits

theorem mono_bound (f : E ⟶ F) [Mono f] : rank E ≤ rank F := by
  obtain ⟨Q,q,_,h⟩ := Bridge.exists_coker f
  rw [Bridge.adds rank h]
  exact le_add_of_nonneg_right (Rules.rank_nonneg Q)

theorem double_bound (f g : E ⟶ F) (p : F ⟶ E) [Mono f]
    (a : f ≫ p = 0) (b : g ≫ p = 𝟙 E) : rank E + rank E ≤ rank F := by
  have e : (g ≫ cokernel.π f) ≫ cokernel.desc f p a = 𝟙 E := by
    rw [Category.assoc,cokernel.π_desc,b]
  have : Mono (g ≫ cokernel.π f) := by
    constructor
    intro Z u v t
    rw [← Category.comp_id u,← Category.comp_id v,← e,← Category.assoc,t,Category.assoc]
  have h := Bridge.elements_exact_of_exact (ShortComplex.exact_cokernel f)
  have w : rank F = rank E + rank (cokernel f) := Bridge.adds rank h
  rw [w]
  exact add_le_add le_rfl (mono_bound (g ≫ cokernel.π f))

end Profile
end ReturnComparison.Gaussian
