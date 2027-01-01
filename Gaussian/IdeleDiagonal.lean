import GaussianModel.SteinbergRankThree.Shimura.Ideles.AdelicBasis
import AutomorphicForms.GeneralLinear.NumberFields.Statements.WeilGroup.Statement
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90

/-! Work with the exact global Weil interface. The diagonal maps
of idèle classes are constructed from the Gaussian adelic maps. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open NumberField Filter Topology Function GaussianFoundations.Ideles
open SteinbergRankThree (adeleMap₃ adeleMap_comp₂ continuous_adeleMap₄ adeleMap_algebraMap₆)
open Maass.Legs.ReciprocityClassField.ClassField (both ext_both adeleMap_both₂ both_self
  exists_classMap arch_adeleMap₃ ev_adeleMap_eq_one_iff)
open GeneralLinearForms.MainStatements₂.Weil2
open GaussianFoundations.Motives (Qbar GalQ)
variable {E F K : Type} [Field E] [NumberField E] [Field F] [NumberField F]
    [Field K] [NumberField K] {W : Candidate}

def push (f : E →+* F) : Idele E →* Idele F := Units.map (adeleMap₃ f).toMonoidHom

theorem push_val (f : E →+* F) (u : Idele E) : (push f u).val = adeleMap₃ f u.val := rfl

theorem have_map (f : E →+* F) :
    ∃ g : Class E →ₜ* Class F, ∀ x : Idele E, g x = (push f x : Class F) :=
  exists_classMap (adeleMap₃ f).toMonoidHom (continuous_adeleMap₄ _)
    fun a => ⟨f a,adeleMap_algebraMap₆ _ _⟩

def inc (f : E →+* F) := (have_map f).choose

theorem inc_mk (f : E →+* F) (x : Idele E) : inc f x = (push f x : Class F) :=
  (have_map f).choose_spec x

theorem inc_comp (f : E →+* F) (g : F →+* K) (x : Class E) :
    inc (g.comp f) x = inc g (inc f x) := by
  obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective x
  rw [inc_mk,inc_mk,inc_mk]
  exact congrArg QuotientGroup.mk (Units.ext (adeleMap_comp₂ f g _))

theorem inc_id (x : Class E) : inc (.id E) x = x := by
  obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective x
  rw [inc_mk]
  have t : ∀ y, adeleMap₃ (.id E) y = y := ext_both (by simp)
  exact congrArg QuotientGroup.mk (Units.ext (t u.val))

theorem real_fixed (f : E →+* E) (s : ℝ) : inc f (real E s) = real E s := by
  unfold real
  rw [inc_mk]
  suffices h : push f (realIdele E s) = realIdele E s by rw [h]
  apply Units.ext
  rw [push_val]
  apply Adele.ext
  · rw [arch_adeleMap₃ f (arch_realIdele _),arch_realIdele]
  intro v
  rw [ev_realIdele]
  exact (ev_adeleMap_eq_one_iff f).mpr (ev_realIdele ..)

theorem induced (f : E →+* F) : Induces f (adeleMap₃ f) := by
  have a (N : Type) [Field N] [NumberField N] :
      both N (1,0) = ((1,0) : Adele N) := by
    apply Prod.ext
    · apply (InfiniteAdeleRing.ringEquiv_mixedSpace N).injective
      change arch (both N (1,0)) = InfiniteAdeleRing.ringEquiv_mixedSpace N 1
      rw [map_one]
      simp
    rfl
  refine ⟨continuous_adeleMap₄ _,adeleMap_algebraMap₆ _,?_⟩
  rw [← a E,adeleMap_both₂,map_one,map_zero,a F]

end WeilDescent
end ReturnComparison.Gaussian
