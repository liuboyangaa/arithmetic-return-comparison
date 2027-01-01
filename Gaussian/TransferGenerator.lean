import Gaussian.TransferCycle

/-! The image in the larger field of a generator lift is the
class of its power. The degree is the order in the cyclic quotient. -/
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

variable [Algebra E F] [IsGalois E F] {τ : Gal(F/E)}

omit [IsGalois E F] [NumberField E] [NumberField F] in
theorem generator_under (a : W.act w i = i.comp τ.toRingEquiv.toRingHom) :
    w ∈ W.sub (i.comp (algebraMap E F)) :=
  sub_act.mpr (by rw [act_comp,a];exact RingHom.ext fun x => congrArg i (τ.commutes x))

theorem transfer_generator (h : W.IsWeil) (g : ∀ σ, σ ∈ Submonoid.powers τ)
    (a : W.act w i = i.comp τ.toRingEquiv.toRingHom) :
    inc (algebraMap E F) (W.artin (i.comp (algebraMap E F)) w) =
      W.artin i (w ^ orderOf τ) := by
  choose y r using transitive h i
  obtain ⟨x,m⟩ := QuotientGroup.mk_surjective (W.artin (i.comp (algebraMap E F)) w)
  rw [← m,inc_mk]
  refine (h.transfer _ _ _ _ i y (induced (algebraMap E F)) r w (generator_under a) x m.symm).trans ?_
  have l : W.act (w^orderOf τ) i = i := by rw [act_pow a,pow_orderOf_eq_one]; rfl
  have k := telescopes h i w y r (orderOf τ)
  rw [l] at k
  have t := transported h (y i)⁻¹ (sub_act.mpr l) (inv_mem (sub_act.mpr (r i)))
  rw [inv_inv] at t
  rw [← t,← k]
  symm
  refine Finset.prod_nbij (fun n : ℕ => W.act (w^n) i)
    (fun n _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub_act.mp
      (generator_under (act_pow a n))⟩) ?_ ?_ (fun _ _ => rfl)
  · intro n b m c e
    change W.act (w^n) i = W.act (w^m) i at e
    rw [act_pow a,act_pow a] at e
    exact pow_injOn_Iio_orderOf (x := τ) (Finset.mem_range.mp b)
      (Finset.mem_range.mp c) (comp_inj i e)
  · intro j b
    obtain ⟨σ,p⟩ := same_over (E := E) (i := i) (j := j) (Finset.mem_filter.mp b).2
    obtain ⟨n,rfl⟩ := g σ
    refine ⟨n % orderOf τ,Finset.mem_range.mpr (Nat.mod_lt _ (orderOf_pos τ)),?_⟩
    change W.act (w^(n % orderOf τ)) i = j
    rw [act_pow a,pow_mod_orderOf,p]

end WeilDescent

end ReturnComparison.Gaussian
