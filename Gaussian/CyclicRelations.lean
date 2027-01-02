import Gaussian.CyclicTotals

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

variable {R : A → B → Prop}

theorem linked_onto (k : Strong S.γ T.γ R) (x) : ∃ y, LinkedAt S T R x y := by
  obtain ⟨b,j⟩ := k.2.2.1.total (S.f x).2
  refine ⟨T.f.symm ((S.f x).1,b),?_⟩
  rw [LinkedAt,T.f.apply_symm_apply]
  exact ⟨rfl,j⟩

theorem linked_gal (k : Strong S.γ T.γ R) {x y} (r : LinkedAt S T R x y) :
    D.gal x = D'.gal y :=
  (S.gal _).symm.trans ((k.2.2.1.same _ _ r.2).trans (T.gal _))

theorem linked_conj (k : Strong S.γ T.γ R) {x y} (r : LinkedAt S T R x y)
    (g : D.Z) (g' : D'.Z) (a : D.gal g = D'.gal g') :
    LinkedAt S T R (g⁻¹ * x * g) (g'⁻¹ * y * g') := by
  have e := k.2.2.1.conj _ _ (S.f g).2⁻¹ (T.f g').2⁻¹ r.2
    (by rw [map_inv,map_inv,S.gal,T.gal,a])
  simp only [LinkedAt,map_mul,map_inv,Prod.fst_mul,Prod.fst_inv,Prod.snd_mul,Prod.snd_inv]
  refine ⟨?_,by simpa only [inv_inv] using e⟩
  rw [r.1]
  simp [mul_comm,mul_left_comm]

open GaussianFoundations.Motives (GalQ)
theorem linked_unique (k : Strong S.γ T.γ R) {x y z}
    (r : LinkedAt S T R x y) (s : LinkedAt S T R x z) :
    ∃ w : D'.Z, D'.gal w = 1 ∧ z = w * y * w⁻¹ := by
  obtain ⟨b,c,l⟩ := (s_full s_char A B { G := GalQ } S.γ T.γ R k).2.1 _ _ _ r.2 s.2
  refine ⟨sec T b,?_,T.f.injective ?_⟩
  · rw [← T.gal,sec_val]
    exact c
  rw [map_mul,map_mul,map_inv,sec_val]
  exact Prod.ext (by simpa using s.1.symm.trans r.1) l

end CyclicLift
end ReturnComparison.Gaussian
