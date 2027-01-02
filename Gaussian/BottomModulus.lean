import Gaussian.RationalWeil

/-! The Artin map at the bottom intermediate field determines the
modulus of an unnormalized source with finite local ties. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open LocalLanglandsTheory NumberField Function Filter
open WeilDeligneTheory
open CharactersWithLocalConditions (Fld Gal IsFrob exists_frob frob_pow)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate atPlace)
open GaussianFoundations.Ideles
open GaussianFoundations.Motives.Fields (layer)
open GaussianFoundations
open GeneralLinearForms.Unique (Cpt)
open Parameters
open scoped Pointwise
variable {W : Candidate} {D D' : Datum} {k : Fld} [NumberField k]
    {φ : D.Z →ₜ* W.W} {φ' : D'.Z →ₜ* W.W}

variable {u : overField D ⊥ →* overWeil W ⊥}


variable {K : Type} [Field K] [NumberField K] {i : K →+* Qb} {e : D.Z ≃ₜ* D'.Z}
open Realization
open RamanujanSelberg (Pl)
variable {Y : Type} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    {G : Frames Y} {ψ : Y →ₜ* W.W}

variable {p : Nat.Primes} {σ : GQ} {m : ℕ}

def bottomWeight (h : W.IsWeil) : W.W →ₜ* Class (⊥ : Fld) :=
  (recip h (incK ⊥)).comp ⟨(MonoidHom.id W.W).codRestrict (W.sub (incK ⊥))
    (fun y => sub_iff.mpr (fixes_bottom (W.gal y))),continuous_id.subtype_mk _⟩

theorem bottom_place (a : Deg (D.P p) p σ (-(m : ℤ))) :
    ∃ v : Pl (⊥ : Fld), pnorm v = p.val ∧ D.Weil (incK ⊥) v p 1 σ (-(m : ℤ)) := by
  have t : D.prime p 1 = D.P p := by
    ext z
    change D.gal 1 • z ∈ D.P p ↔ _
    rw [map_one,one_smul]
  obtain ⟨v,l⟩ := exists_below (p := p) (incK ⊥) (D.max p).1 (D.max p).2
  have j : (p.val : 𝓞 (⊥ : Fld)) ∈ v.asIdeal := (l _).mpr (by rw [map_natCast];exact (D.max p).2)
  obtain ⟨f,n,b,r⟩ := Maass.Legs.exists_pnorm_eq_pow (p := p) (𝔭 := v) j
  have e : f = 1 := le_antisymm (by simpa [IntermediateField.finrank_bot] using b) n
  rw [e,pow_one] at r
  refine ⟨_,r,?_⟩
  rw [LocalLanglandsTheory.Datum.Weil,t]
  exact ⟨l,fixes_bottom σ,by rw [show v.asIdeal.absNorm = p.val from r];exact a⟩

theorem bottom_negative (h : W.IsWeil) (r : Linked G ψ) (t : FiniteTied D u)
    (a : Deg (D.P p) p σ (-(m : ℤ))) (c : SU2) :
    pos (bottomWeight h (tiedMap t (D.w p σ * D.s p c))) = -(m : ℝ) * Real.log p := by
  obtain ⟨v,b,j⟩ := bottom_place a
  let s := of_weil j c
  let y : (v.adicCompletion (⊥ : Fld))ˣ := weilReciprocityMap (pointOf s) ⟨s.σ,test_in_W s⟩
  have e : (W.artin (incK ⊥) (tiedMap t (D.loc p 1 σ c)))⁻¹ =
      GeneralLinearForms.MainStatements₂.Weil2.atPlace v y := by
    exact inv_eq_iff_eq_inv.mpr (tied_lift t s (x := 1) rfl)
  have d := force_norm h r (tiedMap_gal t) j c e
  have q : D.loc p 1 σ c = D.w p σ * D.s p c := by simp [LocalLanglandsTheory.Datum.loc]
  rw [q] at e
  change pos (W.artin (incK ⊥) (tiedMap t (D.w p σ * D.s p c))) = _
  rw [inv_eq_iff_eq_inv.mp e,Ideles.pos_inv]
  change -pos (Ideles.atFin v y : Class (⊥ : Fld)) = _
  have z : pos (Ideles.atFin v y : Class (⊥ : Fld)) = -Real.log ‖y.val‖ :=
    SteinbergRankThree.pos_atFin (K := (⊥ : Fld)) (v := v) y
  rw [z,d,b,Real.log_inv,Real.log_pow,neg_neg,neg_mul]

end WeilDescent
end ReturnComparison.Gaussian
