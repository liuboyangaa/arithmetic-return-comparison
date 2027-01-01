import Gaussian.WeilCentral

/-! Rational descent of a central compact element, with its norm. -/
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

open GaussianFoundations.Motives.Fields Module
open scoped Classical

theorem rational_source [IsGalois ℚ F] (h : W.IsWeil) (g : W.gal u = 1)
    (c : Central W u) (m : pos (W.artin (algebraMap ℚ Qbar) u) = 0) (i : F →+* Qbar) :
    ∃ x : Class ℚ, pos x = 0 ∧ inc (algebraMap ℚ F) x = W.artin i u := by
  obtain ⟨x,r⟩ := class_fixed (E := ℚ) (F := F) (c := W.artin i u)
    fun σ => central_fixed h g c i _ σ.surjective
  have j := central_norm (E := ℚ) h g c i
  rw [show i.comp (algebraMap ℚ F) = algebraMap ℚ Qbar from Subsingleton.elim ..,← r,
    ← map_pow] at j
  have t := inc_inj j
  rw [t,pos_pow] at m
  exact ⟨x,(mul_eq_zero.mp m).resolve_left (by exact_mod_cast (show 0 < finrank ℚ F from finrank_pos).ne'),r⟩

theorem central_down [Algebra E F] [IsGalois E F] (h : W.IsWeil) (g : W.gal u = 1)
    (c : Central W u) {x : Class ℚ} (j : inc (algebraMap ℚ F) x = W.artin i u) :
    W.artin (i.comp (algebraMap E F)) u = inc (algebraMap ℚ E) x ^ finrank E F := by
  apply inc_inj (F := F)
  rw [central_norm h g c i,map_pow,← inc_comp,
    show (algebraMap E F).comp (algebraMap ℚ E) = algebraMap ℚ F from Subsingleton.elim ..,j]

end WeilDescent
end ReturnComparison.Gaussian
