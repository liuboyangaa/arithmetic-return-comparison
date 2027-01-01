import Gaussian.ArithmeticCharts

/-! Every closed operator extension admits the Galois level of an
arithmetic chart. Its local readout is centred by changing the chosen
embedding of Qbar into the p-adic algebraic closure. -/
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

abbrev NumberMap (G : Type) [Group G] [TopologicalSpace G] :=
  Flow.line × G →ₜ* (Flow.prod GalQ)

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem number_level [AlgClosed L] (b : β.Extends α i (.fst _ G)) (E : α.Extension (.prod GalQ)) :
    ∃ (π : NumberMap G) (m : Translations.Level α β i π), m.X = E ∧
      ∀ t, (π t).1 = t.1 := by
  have x : E.β.Extends α E.i (.fst Flow.line GalQ) := E.out
  obtain ⟨f,k⟩ := lift_field x i
  obtain ⟨r,t,u⟩ := induced x b k
  exact ⟨⟨r,induced_continuous t u⟩,⟨E,f,k,u⟩,rfl,t⟩

variable [α.Integral] (b : β.Extends α i (.fst _ G)) {π : NumberMap G}

def project (π : NumberMap G) : Flow.line × G →ₜ* GalQ :=
  (Flow.snd GalQ).comp π

theorem reads_of_level (R : D.Choices β i) (m : Translations.Level α β i π)
    (a : ArithmeticCharts m.X D) (p : Nat.Primes) :
    Reads (project π) (finite b R p) := by
  obtain ⟨l,ι,k⟩ := a.2 p
  obtain ⟨g,_,e⟩ := (R p).level m l
  refine ⟨ι.comp (g.2⁻¹ : GalQ),fun t u => ?_⟩
  let z := (D.adic p).symm (t,u)
  have h : (l.r z).val.2 = res ι t := by rw [k];simp [z]
  change (π ((R p).ι z)).2 =
    PadicAbsoluteGaloisGroup.restrict (ι.comp (g.2⁻¹ : GalQ)) (WeilGroup.gal t)
  rw [e,restrict_comp,inv_inv]
  change g.2 * (l.r z).val.2 * g.2⁻¹ = g.2 * res ι t * g.2⁻¹
  rw [h]

end Coordinates
end ClosureComparison
end ReturnComparison.Gaussian
