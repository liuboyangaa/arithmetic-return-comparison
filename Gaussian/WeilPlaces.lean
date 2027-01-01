import Gaussian.ClassDescent

/-! Realize all the embeddings and their point stabilizers in the
Weil candidate. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open NumberField Filter Topology Function GaussianFoundations.Ideles
open SteinbergRankThree (adeleMap₃ adeleMap_comp₂ continuous_adeleMap₄ adeleMap_algebraMap₆)
open Maass.Legs.ReciprocityClassField.ClassField (both ext_both adeleMap_both₂ both_self
  exists_classMap arch_adeleMap₃ ev_adeleMap_eq_one_iff)
open GeneralLinearForms.MainStatements₂.Weil2
open GaussianFoundations.Motives (Qbar GalQ)
variable {E F K : Type} [Field E] [Field F]
    [Field K] [NumberField K] {W : Candidate}

variable {i : F →+* Qbar} {u v w : W.W}

theorem sub_iff : w ∈ W.sub i ↔ ∀ a, W.gal w (i a) = i a := by
  simp only [Candidate.sub,Subgroup.mem_comap,Subgroup.mem_iInf,
    MulAction.mem_stabilizer_iff]
  rfl

theorem sub_act : w ∈ W.sub i ↔ W.act w i = i :=
  sub_iff.trans ⟨fun h => RingHom.ext h,fun e => RingHom.congr_fun e⟩

theorem sub_comp (f : E →+* F) : W.sub i ≤ W.sub (i.comp f) :=
  fun _ h => sub_iff.mpr fun x => sub_iff.mp h (f x)

theorem act_mul (W : Candidate) (v w : W.W) (i : F →+* Qbar) :
    W.act (v*w) i = W.act v (W.act w i) := by
  apply RingHom.ext
  intro x
  change W.gal (v*w) (i x) = W.gal v (W.gal w (i x))
  rw [map_mul]
  rfl

theorem act_one (W : Candidate) (i : F →+* Qbar) : W.act 1 i = i :=
  sub_act.mp (one_mem _)

theorem act_comp (W : Candidate) (w : W.W) (i : F →+* Qbar) (f : E →+* F) :
    W.act w (i.comp f) = (W.act w i).comp f := rfl

variable [NumberField F]

theorem transitive (h : W.IsWeil) (i j : F →+* Qbar) : ∃ w, W.act w i = j := by
  let := i.toAlgebra
  have : IsScalarTower ℚ F Qbar := .of_algebraMap_eq' (Subsingleton.elim ..)
  let g := j.toRatAlgHom.liftNormal Qbar
  obtain ⟨w,r⟩ := h.onto (.ofBijective g (Algebra.IsAlgebraic.algHom_bijective g))
  refine ⟨w,RingHom.ext fun x => ?_⟩
  change W.gal w (i x) = j x
  rw [r]
  exact j.toRatAlgHom.liftNormal_commutes Qbar x

theorem transported (h : W.IsWeil) (w : W.W) (a : u ∈ W.sub i) (b : w ∈ W.sub i) :
    W.artin i (w * u * w⁻¹) = W.artin i u := by
  simpa only [sub_act.mp b] using (h.abelian _ i).move w u a

end WeilDescent
end ReturnComparison.Gaussian
