import Gaussian.WeilCommutators

/-! Closed stabilizers and the intrinsic Artin homomorphism. -/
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


omit [NumberField F] in
theorem sub_closed (W : Candidate) (i : F →+* Qbar) : IsClosed (W.sub i : Set W.W) := by
  change IsClosed (W.gal ⁻¹' ((⨅ x, MulAction.stabilizer GalQ (i x) : Subgroup GalQ) : Set GalQ))
  apply IsClosed.preimage W.gal.continuous
  rw [Subgroup.coe_iInf]
  exact isClosed_iInter fun x => Subgroup.isClosed_of_isOpen _
    (stabilizer_isOpen_of_isIntegral (K := ℚ) (i x))

def recip (h : W.IsWeil) (i : F →+* Qbar) : W.sub i →ₜ* Class F :=
  { MonoidHom.mk' (fun x : W.sub i => W.artin i x)
      (fun x y => (h.abelian _ i).mul x x.property y y.property) with
    continuous_toFun := (h.abelian _ i).proper.continuous }

theorem recip_apply (h : W.IsWeil) (x : W.sub i) : recip h i x = W.artin i x := rfl

variable [Algebra E F]
omit [NumberField E] in
theorem closed_preimage (h : W.IsWeil) (τ : Gal(F/E)) :
    IsClosed (((boundary τ).range.comap (recip h i).toMonoidHom).map
      (W.sub i).subtype : Set W.W) := by
  exact (sub_closed W i).isClosedEmbedding_subtypeVal.isClosedMap _
    ((boundary_closed τ).preimage (recip h i).continuous)

end WeilDescent
end ReturnComparison.Gaussian
