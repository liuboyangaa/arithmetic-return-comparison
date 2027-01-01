import Gaussian.WeilThrough

/-! The discrepancy cocycle of two maps to the same Weil group. -/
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

def Agrees (α β : Z →* W.W) (i : F →+* Qbar) : Prop :=
  ∀ z, α z ∈ W.sub i → W.artin i (β z) = W.artin i (α z)

def diff (α β : Z →* W.W) (z : Z) := β z * (α z)⁻¹
def Over (α β : Z →* W.W) : Prop := ∀ z, W.gal (α z) = W.gal (β z)

omit [NumberField F] in
theorem sub_diff (m : Over α β) (z : Z) : diff α β z ∈ W.sub i := by
  apply sub_iff.mpr
  intro x
  rw [diff,map_mul,map_inv,m,mul_inv_cancel]
  rfl

theorem artin_inv (h : W.IsWeil) (a : u ∈ W.sub i) :
    W.artin i u⁻¹ = (W.artin i u)⁻¹ :=
  map_inv (recip h i) (⟨u,a⟩ : W.sub i)

theorem diff_trivial (m : Over α β) (h : W.IsWeil) (a : Agrees α β i) {z : Z}
    (p : α z ∈ W.sub i) : W.artin i (diff α β z) = 1 := by
  have q : β z ∈ W.sub i := sub_iff.mpr fun x => by rw [← m];exact sub_iff.mp p x
  rw [diff,(h.abelian _ i).mul _ q _ (inv_mem p),artin_inv h p,a z p,mul_inv_cancel]

variable [IsGalois ℚ F]

theorem conjugate_mem (w : W.W) (a : u ∈ W.sub i) : w*u*w⁻¹ ∈ W.sub i := by
  have t : W.act (w*u) i = i.comp (restrict W i w).toRingEquiv.toRingHom := by
    rw [act_mul,sub_act.mp a,act_restrict]
  exact fixes_scaled t (act_restrict W w i)

theorem crossed_diff (m : Over α β) (h : W.IsWeil) (i : F →+* Qbar) (x y : Z) :
    W.artin i (diff α β (x*y)) = W.artin i (diff α β x) *
      go (restrict W i (α x)) (W.artin i (diff α β y)) := by
  have e : diff α β (x*y) = diff α β x * (α x * diff α β y * (α x)⁻¹) := by
    simp only [diff,map_mul]
    group
  rw [e,(h.abelian _ i).mul _ (sub_diff m _) _ (conjugate_mem _ (sub_diff m _)),
    coordinate_change h _ (restrict W i (α x)).surjective (act_restrict W _ _) (sub_diff m y)]
  rfl

end WeilDescent
end ReturnComparison.Gaussian
