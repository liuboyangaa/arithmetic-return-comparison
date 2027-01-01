import Gaussian.SupplyTime

/-! From literal Keeps in the isogeny theorem to all rational traces,
with all time dependences, powers, branches and SU2 arguments. -/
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

namespace Clock
variable (S : Clock D G) (T : Clock D' H) {w : G ≃ₜ* H}

theorem tr_eq {n : ℕ} {x y : Spectrum.U n} (h : IsConj x y) :
    x.val.trace = y.val.trace := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp h
  rw [Submonoid.coe_mul,Matrix.trace_mul_comm,← Submonoid.coe_mul,inv_mul_cancel_left]

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem first_conj {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [Lie.IsLie A]
    (k : Keeps S.frobenius T.frobenius (fun x y => w x = y)) (ρ : D'.Z →ₜ* A) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ s : Test baseQ, s.p = p → s.m = 1 →
      IsConj (ρ (s.value D').val) (ρ (S.lift T w (s.value D).val)) := by
  filter_upwards [k A (T.observe ρ)] with p b s u m
  subst p
  apply T.conj ρ
  · rw [S.lifted]
    exact (S.first s m).1.trans (T.first s m).1.symm
  · rw [S.lifted]
    exact b _ _ _ (S.first s m).2 (T.first s m).2 rfl

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem rational (h : Correspondence D baseQ) (l : Correspondence D' baseQ)
    (k : Keeps S.frobenius T.frobenius (fun x y => w x = y)) :
    RationalRead (S.lift T w) := by
  rintro _ ⟨n,ρ,rfl⟩
  let e := S.lift T w
  let π := ρ.comp (⟨e.symm.toMonoidHom,e.symm.continuous⟩ : D'.Z →ₜ* D.Z)
  filter_upwards [collapse h (f := tr ρ) ⟨n,ρ,rfl⟩,
    collapse l (f := tr π) ⟨n,π,rfl⟩,S.first_conj T k π] with p b c d s u
  obtain ⟨t,v,r,j⟩ := first_test s
  refine (b s t u r j).trans (Eq.trans ?_ (c s t u r j).symm)
  have m := tr_eq ((d t (v.trans u) j).pow s.m)
  change (π (t.value D').val ^ s.m).val.trace =
    (ρ (e.symm (e (t.value D).val)) ^ s.m).val.trace at m
  rw [e.symm_apply_apply,← map_pow,← map_pow] at m
  exact m.symm

end Clock
end Parameters
end ReturnComparison.Gaussian
