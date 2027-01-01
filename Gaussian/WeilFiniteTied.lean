import Gaussian.WeilBottom

/-! The finite-place part of the all-fields tie condition. Only the
Artin clause of the local maps is retained. The two comaps and the
local reciprocity map are taken in the source conventions. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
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

abbrev overField (D : Datum) (k : Fld) : Subgroup D.Z := (Gal k).comap D.gal
abbrev overWeil (W : Candidate) (k : Fld) : Subgroup W.W :=
  (Gal k).comap W.gal.toMonoidHom

def AtFinite {P : Ideal (𝓞 Qb)} {E : Fld} (ι : WW E P →* overWeil W E) : Prop :=
  ∀ (y : Pt) (σ : WW E P) (τ : y.W), E ≤ y.k → y.P = P → (σ : GQ) = τ →
    (W.artin (incK y.k) (ι σ))⁻¹ = GeneralLinearForms.MainStatements₂.Weil2.atPlace y.v (weilReciprocityMap y τ)

structure FiniteTied (D : Datum) {E : Fld} (u : overField D E →* overWeil W E) : Prop where
  cont : Continuous u
  gal (z) : W.gal (u z) = D.gal z
  fin (p x) : ∃ ι, AtFinite ι ∧ ∀ (σ : WW E (D.prime p x)) c (z : overField D E),
    (z : D.Z) = D.loc p x σ c → u z = ι σ

theorem bottom_gal (g : GQ) : g ∈ Gal ⊥ :=
  (IntermediateField.mem_fixingSubgroup_iff ⊥ _).mpr fun x h => fixes_bottom g ⟨x,h⟩

def liftBottom (D : Datum) : D.Z →ₜ* overField D ⊥ :=
  ⟨(MonoidHom.id _).codRestrict _ (fun x => bottom_gal (D.gal x)),continuous_id.subtype_mk _⟩

variable {u : overField D ⊥ →* overWeil W ⊥}

def tiedMap (h : FiniteTied D u) : D.Z →ₜ* W.W :=
  ⟨(overWeil W ⊥).subtype.comp (u.comp (liftBottom D).toMonoidHom),
    (h.cont.comp (liftBottom D).continuous).subtype_val⟩

theorem tiedMap_gal (h : FiniteTied D u) (z : D.Z) :
    W.gal (tiedMap h z) = D.gal z := h.gal (liftBottom D z)

theorem tiedMap_onto (h : FiniteTied D u) (q : Surjective u) : Surjective (tiedMap h) := by
  intro y
  obtain ⟨z,b⟩ := q ⟨y,bottom_gal (W.gal y)⟩
  exact ⟨z.val,congrArg Subtype.val b⟩

end WeilDescent
end ReturnComparison.Gaussian
