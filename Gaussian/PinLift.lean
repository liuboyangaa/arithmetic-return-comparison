import Gaussian.AllModels

/-! At the real place the rotation conjugator belongs to Pin itself.
It is realized by a time-zero element and is absorbed globally. -/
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
  {o : α.Place} {C : o.Completion} {T : Largest C}
  {o' : α.Place} {B : o'.Completion} {P : Largest B}
open GaussianFoundations.Lie QuaternionForms.Spin


theorem pin_lift (d : P.M.G ≃ₜ* T.M.G)
    (h : T.Y.image (QuaternionForms.inertia _) = pin)
    (l : P.Y.image (QuaternionForms.inertia _) = pin)
    {a : S3} (e : ∀ t, T.Y.rot (d t) = a * P.Y.rot t * a⁻¹)
    (k : ∀ t, QuaternionForms.pos (d t) = QuaternionForms.pos t) :
    ∃ x, QuaternionForms.pos x = 0 ∧ T.Y.rot x = a := by
  have n : a ∈ Subgroup.normalizer pin := by
    apply Subgroup.mem_normalizer_iff.mpr
    intro y
    constructor
    · intro m
      rw [← l,P.Y.image_of_bot P.bot] at m
      obtain ⟨x,i,f⟩ := Subgroup.mem_map.mp m
      change P.Y.rot x = y at f
      rw [← f,← e,← h]
      apply T.Y.rot_mem_image
      exact (k x).trans (show QuaternionForms.pos x = 0 from i)
    · intro m
      rw [← h,T.Y.image_of_bot T.bot] at m
      obtain ⟨x,i,f⟩ := Subgroup.mem_map.mp m
      obtain ⟨x,rfl⟩ := d.surjective x
      change T.Y.rot (d x) = _ at f
      rw [e] at f
      rw [← mul_left_cancel (mul_right_cancel f),← l]
      exact P.Y.rot_mem_image ((k x).symm.trans (show QuaternionForms.pos (d x) = 0 from i))
  rw [normalizer_pin,← h,T.Y.image_of_bot T.bot] at n
  exact Subgroup.mem_map.mp n

end ClosureComparison
end ReturnComparison.Gaussian
