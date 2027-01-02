import Gaussian.NativeDetection
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent.Native
open LocalLanglandsTheory NumberField Function Filter
open WeilDeligneTheory
open CharactersWithLocalConditions (Fld Gal IsFrob exists_frob frob_pow)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate atPlace)
open GaussianFoundations.Ideles
open GaussianFoundations.Motives.Fields (layer)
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

theorem adjust_tests (C : TestComparison D D' e)
    {g : D.Z} (m : D.gal g = 1) : TestComparison D D' (adjust e g) := by
  refine ⟨?_,C.opens,C.base,?_⟩
  · intro z
    rw [adjust_apply,C.lies,map_mul,map_mul,map_inv,m,one_mul,inv_one,mul_one]
  · rintro _ ⟨n,ρ,rfl⟩
    filter_upwards [C.reads _ ⟨n,ρ,rfl⟩] with p a s t
    refine (a s t).trans (Parameters.Clock.tr_eq ?_)
    apply isConj_iff.mpr
    refine ⟨ρ g⁻¹,?_⟩
    rw [← map_inv,← map_mul,← map_mul,inv_inv]
    rfl

theorem test_agrees (h : W.IsWeil)
    (l : ∀ z, W.gal (φ z) = D.gal z) (l' : ∀ z, W.gal (φ' z) = D'.gal z)
    (C : TestComparison D D' e) (m : FullRank h l l' i) :
    Agrees φ.toMonoidHom (φ'.toMonoidHom.comp e.toMonoidHom) i := by
  intro z b
  let x : fieldGroup D i := ⟨z,(on_sub l i z).mp b⟩
  apply class_ext
  intro χ
  exact (test_detect C.lies C.opens C.base C.reads (m χ) x).symm

theorem test_correct (h : W.IsWeil) (q : Surjective φ')
    (l : ∀ z, W.gal (φ z) = D.gal z) (l' : ∀ z, W.gal (φ' z) = D'.gal z)
    (C : TestComparison D D' e)
    (a : ∃ᶠ n in atTop, FullRank h l l' (towerAt n)) :
    ∃ g : D.Z, D.gal g = 1 ∧ TestComparison D D' (adjust e g) ∧
      ∀ z, φ' (adjust e g z) = φ z := by
  have b : Over φ.toMonoidHom (φ'.toMonoidHom.comp e.toMonoidHom) := by
    intro z
    change W.gal (φ z) = W.gal (φ' (e z))
    rw [l,l',C.lies]
  obtain ⟨v,t,d⟩ := rigidity h b (a.mono fun _ m => test_agrees h l l' C m)
  obtain ⟨x,r⟩ := q v⁻¹
  obtain ⟨g,rfl⟩ := e.surjective x
  have k : D.gal g = 1 := by rw [← C.lies,← l',r,map_inv,t,inv_one]
  refine ⟨g,k,adjust_tests C k,fun z => ?_⟩
  have f : φ' (e z) = v * φ z * v⁻¹ := d z
  simp only [adjust_apply,map_mul,map_inv,r,f]
  group


end WeilDescent.Native
end ReturnComparison.Gaussian
