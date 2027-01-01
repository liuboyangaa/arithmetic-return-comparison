import Gaussian.RationalCollapse
import Gaussian.OriginalLift

/-! Only the displayed fields of Close.Gr.Splitting are used.
Metrizability is unnecessary and the compact factor is an argument.
Frobenius uses degree minus ONE. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GeneralLinearForms.Unique GaussianFoundations Function Set Filter Topology
open LocalLanglandsTheory
open scoped Classical
namespace Parameters
open Twisted
variable {D D' : Datum} {K : Type} [Field K] [NumberField K] {η : K →+* Qb}
    {u : Spectrum.positive (fieldGroup D η)} {u' : Spectrum.positive (fieldGroup D' η)}
variable {e : D.Z ≃ₜ* D'.Z} {f g : D.Z → ℂ}
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
abbrev Time := Multiplicative ℝ

structure Clock (D : Datum) (G : Type) [Group G] [TopologicalSpace G] where
  f : D.Z ≃ₜ* Time × G
  modulus (p : Nat.Primes) (σ : GQ) (n : ℤ) (c : SU2) : Deg (D.P p) p σ n →
    (f (D.w p σ * D.s p c)).1.toAdd = n * Real.log p
  γ : G →ₜ* GQ
  gal (z) : γ (f z).2 = D.gal z

namespace Clock
variable (S : Clock D G) (T : Clock D' H) {w : G ≃ₜ* H}

def frobenius (p : Nat.Primes) (x : G) : Prop :=
  ∃ σ c, Deg (D.P p) p σ (-1) ∧ IsConj (S.f (D.w p σ * D.s p c)).2 x

omit [IsTopologicalGroup G] in
theorem onto : Surjective S.γ := fun σ => by
  obtain ⟨z,rfl⟩ := D.onto σ
  exact ⟨_,S.gal z⟩

include S in
theorem open_map [CompactSpace G] : IsOpenMap D.gal := by
  have b : IsOpenQuotientMap S.γ := MonoidHom.isOpenQuotientMap_of_isQuotientMap
    (.of_surjective_continuous S.onto S.γ.continuous)
  have u : (D.gal : D.Z → GQ) = S.γ ∘ Prod.snd ∘ S.f := funext fun z => (S.gal z).symm
  rw [u]
  exact b.isOpenMap.comp (isOpenMap_snd.comp S.f.toHomeomorph.isOpenMap)

omit [IsTopologicalGroup G] in
theorem first (s : Test baseQ) (h : s.m = 1) :
    (S.f (s.value D).val).1 = Multiplicative.ofAdd (-Real.log s.p) ∧
      S.frobenius s.p (S.f (s.value D).val).2 := by
  let σ := D.gal (s.choice D) * s.σ * (D.gal (s.choice D))⁻¹
  have t := first_degree D s h
  have q : (s.value D).val = (s.choice D)⁻¹ * (D.w s.p σ * D.s s.p s.c) * s.choice D := rfl
  rw [q,map_mul,map_mul,map_inv]
  constructor
  · have a := S.modulus _ _ _ s.c t
    change (S.f (D.w s.p σ * D.s s.p s.c)).1.toAdd = _ at a
    simp only [Prod.fst_mul,Prod.fst_inv, mul_comm _ (S.f (s.choice D)).1, ← mul_assoc, mul_inv_cancel,one_mul]
    apply Multiplicative.toAdd.injective
    rw [a]
    simp
  · refine ⟨σ,s.c,t,isConj_iff.mpr ⟨(S.f (s.choice D)).2⁻¹,?_⟩⟩
    simp [mul_assoc]

end Clock
end Parameters
end ReturnComparison.Gaussian
