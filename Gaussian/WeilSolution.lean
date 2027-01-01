import Gaussian.WeilDifference

/-! A simultaneous solution at one finite Galois field.
The lift is chosen in a compact set by removing its real component. -/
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

def Solves (α β : Z →* W.W) (i : F →+* Qbar) (u : W.W) : Prop :=
  u ∈ W.sub i ∧ ∀ z, W.Kills i (β z * (u * α z * u⁻¹)⁻¹)

variable [IsGalois ℚ F]

theorem solves_of (m : Over α β) (h : W.IsWeil) (a : u ∈ W.sub i)
    (r : ∀ z, W.artin i (diff α β z) =
      W.artin i u / go (restrict W i (α z)) (W.artin i u)) : Solves α β i u := by
  refine ⟨a,fun z => ?_⟩
  have b := conjugate_mem (α z) a
  have q := sub_diff (i := i) m z
  have e : β z * (u * α z * u⁻¹)⁻¹ = diff α β z * (α z * u * (α z)⁻¹) * u⁻¹ := by
    unfold diff
    group
  rw [e]
  refine ⟨mul_mem (mul_mem q b) (inv_mem a),?_⟩
  rw [(h.abelian _ i).mul _ (mul_mem q b) _ (inv_mem a),(h.abelian _ i).mul _ q _ b,
    r,artin_inv h a,coordinate_change h _ (restrict W i (α z)).surjective
    (act_restrict W _ _) a]
  exact (congrArg (· * (W.artin i u)⁻¹) (div_mul_cancel (W.artin i u)
    (go (restrict W i (α z)) (W.artin i u)))).trans (mul_inv_cancel _)

theorem finite_solution (m : Over α β) (h : W.IsWeil) (a : Agrees α β i) :
    ∃ u, Solves α β i u ∧ pos (W.artin i u) = 0 := by
  obtain ⟨c,e⟩ := principal_through h ((restrict W i).comp α)
    (fun z => W.artin i (diff α β z)) (crossed_diff m h i)
    fun z k => diff_trivial m h a (sub_restrict.mpr k)
  obtain ⟨u,p,q⟩ := (h.abelian _ i).onto (c / real F (pos c))
  refine ⟨u,solves_of m h p (fun z => ?_),by rw [q];simp⟩
  rw [q,go,map_div,real_fixed,div_div_div_cancel_right]
  exact e z

end WeilDescent
end ReturnComparison.Gaussian
