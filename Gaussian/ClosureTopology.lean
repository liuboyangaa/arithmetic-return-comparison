import Gaussian.ClosureMaps

/-! Time together with all orbit evaluations gives a closed embedding.
This avoids any metrizability hypothesis on the compact global group. -/
noncomputable section
namespace ReturnComparison.Gaussian
open QuaternionForms QuaternionForms.Translations
open GaussianFoundations GaussianFoundations.Laurent Function Topology Set
namespace ClosureComparison
variable {K L J G H : Type} [CField K] [CField L] [CField J]
  [Group G] [TopologicalSpace G] [CompactSpace G]
  [Group H] [TopologicalSpace H]
  {α : Translations K Flow.line} {β : Translations L (Flow.line × G)}
  {δ : Translations J (Flow.line × H)} {i : K →ₒ L} {j : K →ₒ J}
  {f : L →ₒ J}

theorem observation (β : Translations L (Flow.line × G)) (f : L →ₒ J) :
    IsClosedEmbedding (fun s : Flow.line × G => (s.1,fun x => f (β s x))) := by
  have h : Continuous (fun s : Flow.line × G => (s.1,fun x => f (β s x))) :=
    continuous_fst.prodMk (continuous_pi fun x => f.continuous.comp (β.continuous x))
  have r := isProperMap_of_comp_of_t2 h continuous_fst isProperMap_fst_of_compactSpace
  refine IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr ⟨h,?_,r.isClosedMap⟩
  intro s t e
  exact β.eq_of_apply fun x => f.injective (congrFun (congrArg Prod.snd e) x)

theorem induced_continuous {q : Flow.line × H →* Flow.line × G}
    (p : ∀ s, (q s).1 = s.1) (h : ∀ s y, δ s (f y) = f (β (q s) y)) : Continuous q := by
  apply (observation β f).continuous_iff.mpr
  change Continuous fun s => ((q s).1,fun x => f (β (q s) x))
  simp only [p,← h]
  exact continuous_fst.prodMk (continuous_pi fun x => δ.continuous (f x))

end ClosureComparison
end ReturnComparison.Gaussian
