import Gaussian.ClosureTraces

/-! Local comparison with functional equations. We use the original
factor theorems and the source trace formulas for a quotient
representation, with the specified embeddings at every spot. -/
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
open QuaternionForms.Cone QuaternionForms.Spin
variable {D : Coordinates α}
namespace Coordinates
variable [α.Integral] (b : β.Extends α i (.fst _ G)) (R : D.Choices β i)
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {π : Representation ℂ G V}

theorem equation (un : IsUnitaryRep π) {gamma : ℂ → ℂ} {F : Nat.Primes → ℂ → ℂ}
    (a : Usual b R π gamma F) : HasEquation gamma F (Module.finrank ℂ π.invariants) := by
  obtain ⟨Z,d,l,ρ,t,k⟩ := b.exists_rep un
  obtain ⟨_,h⟩ := Integral.out l.X
  let m (s : Spot) := (D.top s).localisation l.X
  have split := h.splits (fun s => (m s).above.isOver.2 (D.above s)) fun s => (m s).B
  obtain ⟨_,u⟩ := h.crossing.choose_spec.exists_terms ρ
  have arch := Factors.arch_real u split h.full (D.top none).bot
    ((m none).local (D.above none) (D.top none).obeys)
    D.real_image D.pin_image a.1 (trace_infinite b R l t (m none))
  have adic (p : Nat.Primes) (y : ℂ) (l' : 1 < y.re) :=
    Factors.factor_prime u split h.full (D.top p).bot
      ((m p).local (D.above p) (D.top p).obeys)
      (D.adic p) (D.rotation p) (D.time_degree p) (a.2 p)
      (trace_finite b R l t p (m p)) (show 0 < y.re from one_pos.trans l')
  obtain ⟨r,e,E⟩ := Factors.hasEquation u arch adic
  rwa [← show r = Module.finrank ℂ π.invariants from Nat.cast_injective (e.symm.trans k)]

theorem decomposes : α.Decomposes β i (infinite b R) (finite b R) := by
  refine ⟨local_infinite b R,local_finite b R,stabilisers b R,?_⟩
  intro V _ _ _ π u
  exact ⟨factors_exist b R u,fun _ _ => equation b R u⟩

end Coordinates
end ClosureComparison
end ReturnComparison.Gaussian
