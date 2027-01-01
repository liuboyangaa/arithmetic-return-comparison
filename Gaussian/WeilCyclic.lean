import Gaussian.WeilPower

/-! In a cyclic extension, the closed derived subgroup downstairs
maps to generator coboundaries upstairs. -/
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


variable [Algebra E F] {τ : Gal(F/E)}
omit [NumberField E] in
theorem quotient_preserves (h : W.IsWeil) (a : W.act w i = i.comp τ.toRingEquiv.toRingHom) :
    Preserves (W.sub i) (fun u => QuotientGroup.mk' (boundary τ).range (W.artin i u)) w := by
  intro u b
  have e := act_times (show W.act (w*u) i = i.comp τ.toRingEquiv.toRingHom by
    rw [act_mul,sub_act.mp b,a]) (act_inverse a)
  rw [mul_inv_cancel] at e
  refine ⟨sub_act.mpr e,?_⟩
  dsimp only
  rw [coordinate_change h _ τ.surjective a b]
  symm
  apply div_eq_one.mp
  rw [← map_div]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨W.artin i u,rfl⟩

theorem cyclic_image [IsGalois E F] (h : W.IsWeil) (g : ∀ σ, σ ∈ Submonoid.powers τ)
    (k : W.Kills (i.comp (algebraMap E F)) u) :
    W.artin i u ∈ (boundary τ).range := by
  obtain ⟨t,a⟩ := transitive h i (i.comp τ.toRingEquiv.toRingHom)
  have m : (⁅W.sub (i.comp (algebraMap E F)),W.sub (i.comp (algebraMap E F))⁆ :
      Subgroup W.W).topologicalClosure ≤
      ((boundary τ).range.comap (recip h i).toMonoidHom).map (W.sub i).subtype := by
    apply Subgroup.topologicalClosure_minimal _ _ (closed_preimage h τ)
    apply Subgroup.commutator_le.mpr
    intro v b w d
    obtain ⟨p,r⟩ := cyclic_comms (split_cyclic g a)
      (fun x e y f => by rw [(h.abelian _ i).mul x e y f,map_mul])
      (quotient_preserves h a) v b w d
    refine ⟨⟨_,p⟩,?_,rfl⟩
    change W.artin i _ ∈ (boundary τ).range
    exact (QuotientGroup.eq_one_iff _).mp r
  obtain ⟨x,d,rfl⟩ := m (((h.abelian _ _).ker _).mp k)
  exact d

end WeilDescent
end ReturnComparison.Gaussian
