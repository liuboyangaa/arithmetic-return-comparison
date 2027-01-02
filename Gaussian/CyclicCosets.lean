import Gaussian.CyclicValues

noncomputable section
namespace ReturnComparison.Gaussian
namespace CyclicLift
open GeneralLinearForms.Unique GaussianFoundations Function Set Filter Topology
open LocalLanglandsTheory NumberField
open Parameters Spectrum WeilDescent WeilDescent.Native Twisted
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
    {D D' : LocalLanglandsTheory.Datum} {A B : Cpt}
    (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
    {Z Z' : Type} [Group Z] [Group Z'] {H : Subgroup Z} {H' : Subgroup Z'}
    {V : Subgroup GQ} {γ : Z →* GQ} {δ : Z' →* GQ}

theorem coset_iff (p : ∀ z, z ∈ H ↔ γ z ∈ V)
    (q : ∀ z, z ∈ H' ↔ δ z ∈ V) {x y : Z} {x' y' : Z'}
    (a : γ x = δ x') (b : γ y = δ y') :
    (QuotientGroup.mk x : Z ⧸ H) = QuotientGroup.mk y ↔
    (QuotientGroup.mk x' : Z' ⧸ H') = QuotientGroup.mk y' := by
  rw [QuotientGroup.eq,QuotientGroup.eq,p,q,map_mul,map_inv,a,b,map_mul,map_inv]

theorem index_pair (p : ∀ z, z ∈ H ↔ γ z ∈ V) (q : ∀ z, z ∈ H' ↔ δ z ∈ V)
    (s : Surjective γ) (v : Surjective δ) :
    ∃ (e : Z ⧸ H ≃ Z' ⧸ H') (t : Z ⧸ H → Z'),
      (∀ j, γ j.out = δ (t j)) ∧ ∀ j, QuotientGroup.mk (t j) = e j := by
  choose f h using v
  let t (j : Z ⧸ H) := f (γ j.out)
  have u (j : Z ⧸ H) : γ j.out = δ (t j) := (h _).symm
  let b (j) : Z' ⧸ H' := QuotientGroup.mk (t j)
  have w : Bijective b := by
    constructor
    · intro x y a
      have k := (coset_iff p q (u x) (u y)).mpr a
      exact x.out_eq.symm.trans (k.trans y.out_eq)
    · intro y
      obtain ⟨x,r⟩ := s (δ y.out)
      let j : Z ⧸ H := QuotientGroup.mk x
      exact ⟨j,((coset_iff p q (u j) r).mp j.out_eq).trans
        y.out_eq⟩
  exact ⟨Equiv.ofBijective b w,t,u,fun _ => rfl⟩

end CyclicLift
end ReturnComparison.Gaussian
