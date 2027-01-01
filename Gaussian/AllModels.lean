import Gaussian.ShiftTower

/-! Full changes of local model. No shared completion or chosen place. -/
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


omit [CompactSpace G] in
theorem change_all [α.Integral] (b : β.Extends α i (.fst _ G)) {s : QuaternionForms.Cone.Spot}
    (h : o.IsOver s) (l : o'.IsOver s)
    (U : Translations.Embedding β i T) (V : Translations.Embedding β i P)
    (inj : Injective V.ι) :
    ∃ (d : P.M.G ≃ₜ* T.M.G) (g : Flow.line × G) (a : S3),
      g.1 = 1 ∧ ∀ t, V.ι t * g = g * U.ι (d t) ∧
        T.Y.rot (d t) = a * P.Y.rot t * a⁻¹ ∧ QuaternionForms.pos (d t) = QuaternionForms.pos t := by
  obtain ⟨σ,j,r,a,u,base,eq,rot⟩ := move_tower h l T P
  let y : Flow.line × G := (σ,1)
  let F := j.comp (U.e.comp (β y))
  obtain ⟨g,t,f⟩ := b.conjugate F V.e (by
    intro x
    change V.e (i x) = j (U.e (β y (i x)))
    rw [V.base,b.apply_map,U.base,← base]
    rfl)
  have cm (w : Flow.line × G) : w * y = y * w := Prod.ext
    ((show ∀ a b : Multiplicative ℝ, a * b = b * a from mul_comm) _ _)
    ((mul_one w.2).trans (one_mul _).symm)
  have e (v x) : P.M.T v (F x) = F (β (U.ι (r v)) x) := by
    change P.M.T v (j (U.e (β y x))) = j (U.e (β y (β _ x)))
    rw [eq,U.equivariant,← β.mul_apply,← β.mul_apply,cm]
  have m (v) : V.ι v * g = g * U.ι (r v) := by
    apply β.eq_of_apply
    intro x
    apply F.injective
    rw [β.mul_apply,β.mul_apply,← f,← V.equivariant,f,e]
  have z : Injective r := by
    intro x w p
    apply inj
    apply mul_right_cancel (b := g)
    rw [m,m,p]
  obtain ⟨d,k⟩ := scaled_iso r ⟨z,u⟩
  exact ⟨d,g,a,t,fun v => by rw [k]; exact ⟨m v,rot v,r.pos_map v⟩⟩

end ClosureComparison
end ReturnComparison.Gaussian
