import Gaussian.NativeIsogeny
noncomputable section
namespace ReturnComparison.Gaussian
open GeneralLinearForms.Unique GaussianFoundations Function Set Filter Topology
open LocalLanglandsTheory
open scoped Classical
namespace WeilDescent.Native
open Parameters
open Twisted
variable {D D' : Datum} {K : Type} [Field K] [NumberField K] {η : K →+* Qb}
    {u : Spectrum.positive (fieldGroup D η)} {u' : Spectrum.positive (fieldGroup D' η)}
variable {e : D.Z ≃ₜ* D'.Z} {f g : D.Z → ℂ}
open NumberField
open Maass.Legs (mem_primesAbove exists_pnorm_eq_pow)
open scoped Pointwise


theorem test_collapse (h : CompleteTests D) (k : IsUnitaryRepCharacter f) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ s t : Test baseQ, s.p = p → t.v = s.v → t.m = 1 →
      f (s.value D).val = f ((t.value D).val ^ s.m) := by
  let u : Spectrum.positive (fieldGroup D baseQ) := ⟨_,restriction_positive k baseQ⟩
  obtain ⟨_,ρ,w,j⟩ := matrix_form u
  obtain ⟨a,l⟩ := h.2 _ _ w
  have b : recording D baseQ u = moments baseQ a := j ▸ reads_unr w l
  have r := tests_rational.mp (Germ.coe_eq.mp (show (↑(fun s : Test baseQ => u.val (s.value D)) :
    Values baseQ) = ↑(fun s : Test baseQ => ((a s.v).map (· ^ s.m)).sum) from b))
  filter_upwards [r] with p m s t v n d
  have z := m (t.power s.m) ((t.prime_unique (n.symm ▸ s.above)).trans v)
  rw [power_value] at z
  refine (m s v).trans (Eq.trans ?_ z.symm)
  simp [Test.power,n,d]


variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
variable (S : Parameters.Clock D G) (T : Parameters.Clock D' H) {w : G ≃ₜ* H}
omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem test_rational (h : CompleteTests D) (l : CompleteTests D')
    (k : Keeps S.frobenius T.frobenius (fun x y => w x = y)) :
    RationalRead (S.lift T w) := by
  rintro _ ⟨n,ρ,rfl⟩
  let e := S.lift T w
  let π := ρ.comp (⟨e.symm.toMonoidHom,e.symm.continuous⟩ : D'.Z →ₜ* D.Z)
  filter_upwards [test_collapse h (f := tr ρ) ⟨n,ρ,rfl⟩,
    test_collapse l (f := tr π) ⟨n,π,rfl⟩,S.first_conj T k π] with p b c d s u
  obtain ⟨t,v,r,j⟩ := first_test s
  refine (b s t u r j).trans (Eq.trans ?_ (c s t u r j).symm)
  have m := Parameters.Clock.tr_eq ((d t (v.trans u) j).pow s.m)
  change (π (t.value D').val ^ s.m).val.trace =
    (ρ (e.symm (e (t.value D).val)) ^ s.m).val.trace at m
  rw [e.symm_apply_apply,← map_pow,← map_pow] at m
  exact m.symm


end WeilDescent.Native
end ReturnComparison.Gaussian
