import Gaussian.AlignReadout

/-! Pointed global and local diagrams on independent closed extensions.
The central time splitting is addressed separately. -/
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
variable [α.Integral] (b : β.Extends α i (.fst _ G)) (d : δ.Extends α j (.fst _ H))
    (R : D.Choices β i) (S : D'.Choices δ j) [AlgClosed L] [AlgClosed J]
    (h : α.Hypothesis) (spin : ∀ p : Nat.Primes, α.HasSpin p)
    {π : Flow.line × G →ₜ* GalQ} {ρ : Flow.line × H →ₜ* GalQ}


theorem pointed (a : ∀ p, Reads π (finite b R p)) (c : ∀ p, Reads ρ (finite d S p)) :
    ∃ (u : L →ₒ J) (w : (Flow.line × H) ≃ₜ* (Flow.line × G)),
      (∀ v, u (i v) = j v) ∧ Transports β δ u w ∧ ∀ v, π (w v) = ρ v := by
  obtain ⟨f,q,e,k⟩ := comparison b d
  let ψ : Flow.line × G →ₜ* GalQ := ρ.comp ⟨q.symm.toMonoidHom,q.symm.continuous⟩
  have r (p : Nat.Primes) : Reads ψ (finite b (pullChoices e k S) p) := by
    obtain ⟨ι,l⟩ := c p
    refine ⟨ι,fun t y => ?_⟩
    rw [← (strict b d e k S).2]
    change ρ (q.symm (q _)) = _
    rw [q.symm_apply_apply,l]
  obtain ⟨z,m,_⟩ := readout_unique b R (pullChoices e k S) a r
  obtain ⟨g,t,rfl⟩ := readout_onto b R a z
  refine adjust b e k t (fun s => ?_)
  have z := m (q s)
  change ρ (q.symm (q s)) * _ = _ at z
  rwa [q.symm_apply_apply] at z

def Commutes (R : D.Choices β i) (S : D'.Choices δ j)
    (q : (Flow.line × H) ≃ₜ* (Flow.line × G)) (g : Spot → Flow.line × G) : Prop :=
  (∀ s, (g s).1 = 1) ∧
  (∀ t, q (infinite d S t) * g none = g none * infinite b R t) ∧
  ∀ p t, q (finite d S p t) * g p = g p * finite b R p t

include h spin in
omit [AlgClosed J] in
theorem every_transport (e : ∀ t, f (i t) = j t) (k : Transports β δ f q)
    (a : ArithmeticChoice D) (c : ArithmeticChoice D') :
    ∃ g, Commutes b d R S q g :=
  normalized_comparison b R (pullChoices e k S) h spin a c

include h spin in
theorem all_diagrams (a : ArithmeticChoice D) (c : ArithmeticChoice D')
    (l : ∀ p, Reads π (finite b R p)) (m : ∀ p, Reads ρ (finite d S p)) :
    ∃ (u : L →ₒ J) (w : (Flow.line × H) ≃ₜ* (Flow.line × G)) (g : Spot → Flow.line × G),
      (∀ v, u (i v) = j v) ∧ Transports β δ u w ∧ (∀ v, π (w v) = ρ v) ∧
      Commutes b d R S w g ∧
      α.Decomposes β i (infinite b R) (finite b R) ∧
      α.Decomposes δ j (infinite d S) (finite d S) := by
  obtain ⟨u,w,e,k,n⟩ := pointed b d R S l m
  obtain ⟨g,y⟩ := every_transport b d R S h spin e k a c
  exact ⟨u,w,g,e,k,n,y,decomposes _ _,decomposes _ _⟩

end Coordinates
end ClosureComparison
end ReturnComparison.Gaussian
