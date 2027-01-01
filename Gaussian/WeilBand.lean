import Gaussian.WeilSolution

/-! Compactness at one field gives compactness at the rational field.
Bound all powers instead of imposing a norm compatibility hypothesis. -/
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

variable {Z : Type} [Group Z] {α β : Z →* W.W}

def band (W : Candidate) (i : F →+* Qbar) : Set W.W :=
  {u | u ∈ W.sub i ∧ pos (W.artin i u) = 0}

theorem band_compact (h : W.IsWeil) (i : F →+* Qbar) : IsCompact (band W i) := by
  convert (((h.abelian _ i).proper.isCompact_preimage isCompact_ker).image
    continuous_subtype_val) using 1
  ext u
  exact ⟨fun p => ⟨⟨u,p.1⟩,p.2,rfl⟩,by rintro ⟨x,a,rfl⟩;exact ⟨x.property,a⟩⟩

theorem in_rational_band (h : W.IsWeil) (a : u ∈ band W i) :
    u ∈ band W (algebraMap ℚ Qbar) := by
  let j := algebraMap ℚ Qbar
  let v : W.W → W.sub j := fun x => ⟨x,over_rat W x j⟩
  let f : W.W → ℝ := fun x => |pos (W.artin j x)|
  have c : Continuous f := (continuous_pos.comp ((recip h j).continuous.comp
    (continuous_id.subtype_mk (fun x => over_rat W x j)))).abs
  refine ⟨over_rat W _ _,?_⟩
  change pos (W.artin j u) = 0
  by_contra e
  have t := abs_pos.mpr e
  obtain ⟨M,b⟩ := ((band_compact h i).image c).bddAbove
  obtain ⟨n,r⟩ := exists_nat_gt (M / |pos (W.artin j u)|)
  have d (k : F →+* Qbar) (l : u ∈ W.sub k) :
      W.artin k (u^n) = (W.artin k u)^n :=
    map_pow (recip h k) (⟨u,l⟩ : W.sub k) n
  have l : u^n ∈ band W i := ⟨pow_mem a.1 n,by rw [d _ a.1,pos_pow,a.2,mul_zero]⟩
  have m : f (u^n) ≤ M := b ⟨_,l,rfl⟩
  change |pos (W.artin j (u^n))| ≤ M at m
  rw [show W.artin j (u^n) = W.artin j u ^ n from map_pow (recip h j) (v u) n,
    pos_pow,abs_mul,Nat.abs_cast] at m
  exact (not_lt.mpr m) ((div_lt_iff₀ t).mp r)

end WeilDescent
end ReturnComparison.Gaussian
