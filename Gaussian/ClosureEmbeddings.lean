import Gaussian.LocalCoordinates

/-! Closure-dependent choices consist only of embeddings into
the same top local extensions. -/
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

abbrev Choices (D : Coordinates α) (β : Translations L (Flow.line × G)) (i : K →ₒ L) :=
  ∀ s : Spot, Translations.Embedding β i (D.top s)

variable [α.Integral] (b : β.Extends α i (.fst _ G)) (R : D.Choices β i)
include b in
theorem choices (D : Coordinates α) : Nonempty (D.Choices β i) :=
  ⟨fun s => (b.nonempty_embedding (D.top s)).some⟩

def mapAt (s : Spot) : (D.top s).M.G →ₜ* Flow.line × G :=
  ⟨(R s).ι,(R s).continuous b⟩

def infinite : WeilReal →ₜ* Flow.line × G :=
  (mapAt b R none).comp D.real.symm

def finite (p : Nat.Primes) : WeilGroup p × S3 →ₜ* Flow.line × G :=
  (mapAt b R p).comp (D.adic p).symm

theorem local_infinite :
    α.IsLocalMap β i ⊤ (·.1.1) (infinite b R) := by
  refine ⟨D.place none,D.cmp none,_,D.real,(R none).e,D.above none,(D.top none).top,
    ⟨_,_,(D.top none).obeys,(D.top none).bot,D.real_image⟩,(R none).base,fun t x => ?_⟩
  simp [infinite]
  exact (R none).equivariant t x

theorem local_finite (p : Nat.Primes) :
    α.IsLocalMap β i (.zmultiples (Real.log p)) WeilGroup.weilToQuaternion (finite b R p) := by
  refine ⟨D.place p,D.cmp p,_,D.adic p,(R p).e,D.above p,(D.top p).top,
    ⟨_,_,(D.top p).obeys,(D.top p).bot,D.adic_image p⟩,(R p).base,fun t x => ?_⟩
  simp [finite]
  exact (R p).equivariant t x

theorem faithful [AlgClosed L] (h : α.Hypothesis) (spin : ∀ p : Nat.Primes, α.HasSpin p) :
    Injective (infinite b R) ∧ ∀ p, Injective (finite b R p) :=
  ⟨(h.injective (R none) (D.above _) h.infinity).comp D.real.symm.injective,
    fun p => (h.injective (R p) (D.above p) (spin p)).comp (D.adic p).symm.injective⟩

end Coordinates
end ClosureComparison
end ReturnComparison.Gaussian
