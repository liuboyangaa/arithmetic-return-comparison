import Gaussian.WeilFibre

/-! The intrinsic norm formula on a Galois stabilizer. -/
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

variable {i : F →+* Qbar} {u v w : W.W}


open scoped Classical
variable [Algebra E F] [IsGalois E F]
theorem galois_product (h : W.IsWeil) (a : u ∈ W.sub i) :
    inc (algebraMap E F) (W.artin (i.comp (algebraMap E F)) u) =
      ∏ σ : Gal(F/E), inc σ.toRingEquiv.toRingHom (W.artin i u) := by
  choose y r using transitive h i
  rw [transfer_fibre h _ a y r]
  symm
  refine Finset.prod_nbij (fun σ : Gal(F/E) => i.comp (σ⁻¹).toRingEquiv.toRingHom)
    (fun σ _ => ?_) (fun σ _ τ _ e => inv_injective (comp_inj i e)) ?_ (fun σ _ => ?_)
  · simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact RingHom.ext fun x => congrArg i ((σ⁻¹).commutes x)
  · intro j hj
    obtain ⟨σ,r⟩ := same_over (E := E) (i := i) (j := j) (Finset.mem_filter.mp hj).2
    exact ⟨σ⁻¹, Finset.mem_univ _, by simpa only [inv_inv] using r⟩
  · let j := i.comp (σ⁻¹).toRingEquiv.toRingHom
    have e := act_inverse (σ := σ⁻¹) (r j)
    rw [inv_inv] at e
    have b := sub_act.mp (sub_comp (σ⁻¹).toRingEquiv.toRingHom a)
    rw [b]
    simpa only [inv_inv] using (coordinate_change h _ σ.surjective e a).symm

end WeilDescent
end ReturnComparison.Gaussian
