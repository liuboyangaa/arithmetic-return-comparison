import Gaussian.LocalPointwise

/-! Transport readouts to an arbitrary metrizable level through
which the character factors. No isomorphism between number towers
is assumed. -/
noncomputable section
namespace ReturnComparison.Gaussian
open QuaternionForms QuaternionForms.Translations
open GaussianFoundations GaussianFoundations.Laurent Function Topology Set
namespace ClosureComparison
variable {K L J G H : Type} [CField K] [CField L] [CField J]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  {α : Translations K Flow.line} {β : Translations L (Flow.line × G)}
  {δ : Translations J (Flow.line × H)} {i : K →ₒ L} {j : K →ₒ J}
  {f : L →ₒ J}
  {q : (Flow.line × H) ≃ₜ* (Flow.line × G)}
open GaussianFoundations.Lie QuaternionForms.Spin QuaternionForms.Cone
open ShtukaTheory QuaternionForms.Weil QuaternionForms.Weil.Numbers
namespace Coordinates
variable {D D' : Coordinates α} {E : α.Extension (.prod GalQ)}
variable {Z : Flow} {r : Flow.line × G →ₜ* Z} {χ : Z →ₜ* GalQ}
open GaussianFoundations.Motives (IsFrobenius eventually_inertia_subset)
open GaussianFoundations.Motives.Conductors Filter MeasureTheory


def Tests (X : α.Extension Z) (χ : Z →ₜ* GalQ) (p : Nat.Primes) : Prop :=
  ∃ o : X.β.Place, o.IsOver p ∧
    (∀ z ∈ o.D, Z.pos z = 0 → χ z ∈ Motives.inertia p) ∧
    ∃ z ∈ o.D, Z.pos z = Real.log p ∧ IsFrobenius p (χ z)

theorem degree_frob (p : Nat.Primes) (ι : Qbar →ₐ[ℚ] PadicAlgCl p)
    {t : WeilGroup p} (h : WeilGroup.deg t = 1) : IsFrobenius p (res ι t) :=
  ⟨QuaternionForms.Weil.Numbers.place ι,inferInstance,prime_mem ι,fun x => by simpa using res_smul ι (j := 1) (by simpa using h) x⟩

variable [α.Integral] (b : β.Extends α i (.fst _ G)) (R : D.Choices β i)

theorem level_tests (m : Translations.Level α β i r) (p : Nat.Primes)
    (k : Reads (χ.comp r) (finite b R p)) : Tests m.X χ p := by
  obtain ⟨ι,a⟩ := k
  let l := (D.top p).localisation m.X
  obtain ⟨g,_,e⟩ := (R p).level m l
  have eq (x : (D.top p).M.G) :
      χ (l.r x) = res (ι.comp (χ g)) (D.adic p x).1 := by
    have d : χ (r ((R p).ι x)) = res ι (D.adic p x).1 := by
      have j := a (D.adic p x).1 (D.adic p x).2
      change χ (r ((R p).ι ((D.adic p).symm _))) = _ at j
      simpa only [Prod.mk.eta,ContinuousMulEquiv.symm_apply_apply] using j
    change χ (l.r x) = PadicAbsoluteGaloisGroup.restrict _ (WeilGroup.gal _)
    rw [restrict_comp]
    rw [e,map_mul,map_mul,map_inv] at d
    change χ (l.r x) = (χ g)⁻¹ * res ι _ * χ g
    rw [← d]
    group
  have t (x : (D.top p).M.G) : Z.pos (l.r x) =
      WeilGroup.deg (D.adic p x).1 * Real.log p :=
    (l.r.pos_map _).trans (D.time_degree p _)
  refine ⟨l.o,l.above.isOver.mpr (D.above p),fun z u v => ?_,?_⟩
  · obtain ⟨x,h⟩ := l.surjective ⟨z,u⟩
    obtain rfl : (l.r x).val = z := congrArg Subtype.val h
    rw [eq]
    apply res_mem_inertia
    rw [t,mul_eq_zero,or_iff_left (log_prime_pos p).ne',Int.cast_eq_zero] at v
    exact v
  obtain ⟨w,k⟩ := D.degree_one p
  let x := (D.adic p).symm (w,1)
  have n : WeilGroup.deg (D.adic p x).1 = 1 := by simp [x,k]
  exact ⟨_,(l.r x).property,by rw [t,n];simp,by rw [eq];exact degree_frob p _ n⟩

end Coordinates
end ClosureComparison
end ReturnComparison.Gaussian
