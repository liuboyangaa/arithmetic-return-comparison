import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Kummer
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.UniformiserValue
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.WreathProductKernel

/-! Push a regular permutation module down along a finite equivariant
relation. No division by the size of a fibre is available in ZMod m. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace OpenGroups
open GeneralLinearForms.Unique GaussianFoundations Subgroup Function
open scoped Classical Topology

variable {G : Type} [Group G] {H : Subgroup G} {L : Subgroup G} {V : Subgroup H}

def fibre (V : Subgroup H) (L : Subgroup G) (x : H ⧸ V) (y : G ⧸ L) : Prop :=
  ∃ h : H, QuotientGroup.mk h = x ∧ QuotientGroup.mk (h : G) = y

theorem fibre_smul (h : H) (x : H ⧸ V) (y : G ⧸ L) :
    fibre V L (h • x) ((h : G) • y) ↔ fibre V L x y := by
  have move (a : H) (u : H ⧸ V) (v : G ⧸ L) (q : fibre V L u v) :
      fibre V L (a • u) ((a : G) • v) := by
    obtain ⟨b,rfl,rfl⟩ := q
    exact ⟨a*b,rfl,rfl⟩
  exact ⟨fun m => by simpa using move h⁻¹ _ _ m,move h x y⟩

theorem fibre_section (l : L.comap H.subtype ≤ V) :
    ∃ s : H ⧸ V → G ⧸ L, ∀ x t, fibre V L x (s t) ↔ x = t := by
  choose f hf using (fun t : H ⧸ V => QuotientGroup.mk_surjective t)
  refine ⟨fun t => QuotientGroup.mk (f t : G),fun x t => ⟨?_,?_⟩⟩
  · rintro ⟨a,rfl,u⟩
    have r : (a : G)⁻¹ * (f t : G) ∈ L := (QuotientGroup.eq (s := L)).mp u
    exact (QuotientGroup.eq.mpr (l (show a⁻¹ * f t ∈ L.comap H.subtype from r))).trans (hf t)
  · rintro rfl
    exact ⟨f x,hf x,rfl⟩

variable [Fintype (G ⧸ L)] {m : ℕ}
def traceDown (V : Subgroup H) (w : G ⧸ L → ZMod m) (x : H ⧸ V) : ZMod m :=
  ∑ y, if fibre V L x y then w y else 0

theorem trace_onto (l : L.comap H.subtype ≤ V) :
    Surjective (traceDown (m := m) (L := L) V) := by
  obtain ⟨s,k⟩ := fibre_section l
  have u : Injective s := fun {x t} e => (k x t).mp (e ▸ (k x x).mpr rfl)
  intro w
  refine ⟨extend s w 0,funext fun x => ?_⟩
  unfold traceDown
  rw [Fintype.sum_eq_single (s x), ite_eq_left ((k x x).mpr rfl), u.extend_apply]
  intro y n
  split
  next h =>
    apply extend_apply'
    rintro ⟨t,rfl⟩
    exact n (congrArg s ((k x t).mp h).symm)
  next => rfl

theorem trace_rule (v w : G ⧸ L → ZMod m) (h : H) (x : H ⧸ V) :
    traceDown V (fun y => v y + w ((h : G) • y)) x =
      traceDown V v x + traceDown V w (h • x) := by
  unfold traceDown
  have j (y : G ⧸ L) :
      (if fibre V L x y then v y + w ((h : G) • y) else 0) =
        (if fibre V L x y then v y else 0) +
        (if fibre V L x y then w ((h : G) • y) else 0) := by
    split <;> simp
  simp only [j, Finset.sum_add_distrib]
  congr 1
  apply Fintype.sum_equiv (MulAction.toPerm (h : G))
  intro y
  simp only [MulAction.toPerm_apply, fibre_smul]

end OpenGroups

end ReturnComparison.Gaussian
