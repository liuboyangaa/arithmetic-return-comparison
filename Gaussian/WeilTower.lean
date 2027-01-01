import Gaussian.WeilClosed
import GaussianModel.Foundations.Motives.NumberFields.Embedding.Matrices

/-! A cofinal subsequence of the original Galois tower suffices.
No coherence of a preselected family of finite-level solutions is assumed. -/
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
open GaussianFoundations.Motives.Fields

def towerAt (n : ℕ) := algebraMap (layer n) Qbar

def Cofinal (α β : Z →* W.W) : Prop :=
  ∃ᶠ n in atTop, Agrees α β (towerAt n)

theorem all_layers (h : W.IsWeil) (m : Over α β) (t : Cofinal α β) :
    ∃ u, ∀ n, Solves α β (towerAt n) u := by
  have k := band_compact h (algebraMap ℚ Qbar)
  let A := fun n => {u | Solves α β (towerAt n) u}
  suffices f : ∀ s : Finset ℕ, (band W (algebraMap ℚ Qbar) ∩ ⋂ n ∈ s, A n).Nonempty by
    obtain ⟨u,_,r⟩ := k.inter_iInter_nonempty A (fun n => closed_test h _ _ _) f
    exact ⟨u,Set.mem_iInter.mp r⟩
  intro s
  have c : ∀ᶠ l in atTop, ∀ n ∈ s, ∃ j : layer n →+* layer l, (towerAt l).comp j = towerAt n :=
    (eventually_all_finite s.finite_toSet).mpr fun n _ =>
      NumberFieldEmbedding.eventually_factors (towerAt n)
  obtain ⟨l,a,r⟩ := (Filter.Frequently.and_eventually t c).exists
  obtain ⟨u,d,b⟩ := finite_solution m h a
  refine ⟨u,in_rational_band h (i := towerAt l) ⟨d.1,b⟩,Set.mem_iInter₂.mpr fun n p => ?_⟩
  obtain ⟨j,e⟩ := r n p
  change Solves α β (towerAt n) u
  exact e ▸ solves_down h d j

theorem solve_every (h : W.IsWeil) (r : ∀ n, Solves α β (towerAt n) u)
    (i : F →+* Qbar) : Solves α β i u := by
  obtain ⟨n,j,e⟩ := (NumberFieldEmbedding.eventually_factors i).exists
  rw [← e]
  exact solves_down h (r n) j

end WeilDescent
end ReturnComparison.Gaussian
