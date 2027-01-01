import GaussianModel.QuaternionForms.LocalFactors.MetrisableSubextensions

/-! Pull translations back through an embedding over the base.
No choice of splitting of time besides those in the original
Extends data is assumed to be functorial. -/
noncomputable section
namespace ReturnComparison.Gaussian
open QuaternionForms QuaternionForms.Translations
open GaussianFoundations GaussianFoundations.Laurent Function Topology Set
namespace ClosureComparison
variable {K L J G H : Type} [CField K] [CField L] [CField J]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {α : Translations K Flow.line} {β : Translations L (Flow.line × G)}
  {δ : Translations J (Flow.line × H)} {i : K →ₒ L} {j : K →ₒ J}
  {f : L →ₒ J}

theorem lift_field [AlgClosed J] (b : β.Extends α i (.fst _ G)) (j : K →ₒ J) :
    ∃ f : L →ₒ J, ∀ t, f (i t) = j t := by
  have := b.compactSpace
  obtain ⟨f,k⟩ := b.galois.isGalois.exists_lift j
  exact ⟨f,fun t => congr($k t)⟩

theorem onto_field [AlgClosed L] (d : δ.Extends α j (.fst _ H))
    (e : ∀ t, f (i t) = j t) : Surjective f := by
  obtain ⟨g,r⟩ := lift_field d i
  obtain ⟨a,_,k⟩ := d.conjugate (.id J) (f.comp g) (by simp [r,e])
  exact fun y => ⟨g (δ a⁻¹ y), (k _).trans (δ.apply_inv_apply _ _)⟩

omit [IsTopologicalGroup H] in
theorem lifts (b : β.Extends α i (.fst _ G)) (d : δ.Extends α j (.fst _ H))
    (e : ∀ t, f (i t) = j t) (σ : Flow.line × H) :
    ∃ g : Flow.line × G, g.1 = σ.1 ∧ ∀ y, δ σ (f y) = f (β g y) := by
  obtain ⟨t,h,l⟩ := b.conjugate (f.comp (β (σ.1,1))) ((δ σ).comp f) (by
    simp [d.apply_map,b.apply_map,e])
  exact ⟨t * (σ.1,1), by simpa using h, by simpa [β.mul_apply] using l⟩

omit [IsTopologicalGroup H] in
theorem induced (b : β.Extends α i (.fst _ G)) (d : δ.Extends α j (.fst _ H))
    (e : ∀ t, f (i t) = j t) :
    ∃ q : Flow.line × H →* Flow.line × G, (∀ σ, (q σ).1 = σ.1) ∧
      ∀ σ y, δ σ (f y) = f (β (q σ) y) := by
  choose q h l using lifts b d e
  refine ⟨MonoidHom.mk' q ?_,h,l⟩
  intro g k
  exact β.eq_of_apply fun y => f.injective (by simp only [β.mul_apply,← l,δ.mul_apply])

end ClosureComparison
end ReturnComparison.Gaussian
