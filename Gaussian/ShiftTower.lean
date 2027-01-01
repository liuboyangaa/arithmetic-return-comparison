import Gaussian.ScaleCover

/-! Local towers over translated places. The rotation is compared by
two near quotients, one for the valuation scale and one for the tower. -/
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


theorem move_tower [α.Integral] {s : QuaternionForms.Cone.Spot} (h : o.IsOver s) (l : o'.IsOver s)
    (T : Largest C) (P : Largest B) :
    ∃ (σ : Flow.line) (j : T.M.L →ₒ P.M.L) (r : ScaledHom P.M.G T.M.G) (a : S3),
      Surjective r ∧ (∀ x, j (T.M.φ (C.ι (α σ x))) = P.M.φ (B.ι x)) ∧
      (∀ t x, P.M.T t (j x) = j (T.M.T (r t) x)) ∧
      ∀ t, T.Y.rot (r t) = a * P.Y.rot t * a⁻¹ := by
  obtain ⟨σ,q⟩ := α.arithmetic.choose_spec.conjugate h l
  obtain ⟨c⟩ := germ_change q C B
  obtain ⟨N,d,b,j,_,k,e,φ,n⟩ := transfer_cover c T.M
  obtain ⟨f,r,g,v,_⟩ := Scaling.Covering.exists_tower (P.top N)
  obtain ⟨Δ,_,_⟩ := exists_obeys N
  have z := T.obeys.pull T.bot Δ n
  obtain ⟨a,p⟩ := z.pull_eq_conj P.obeys v.isQuot.nearQuot
    ((T.Y.pull_H d).trans T.bot)
  refine ⟨c.σ,f.toOpHom.comp j,d.comp r,a,b.2.comp v.surjective,
    fun x => ?_, fun t x => ?_, fun t => ?_⟩
  · change f (j (T.M.φ (C.ι (α c.σ x)))) = _
    rw [← c.base,← k,g]
  · change P.M.T t (f (j x)) = f (j (T.M.T (d (r t)) x))
    rw [v.apply_map,e]
  · have m : (t,T.Y.rot (d (r t))) ∈ ((T.Y.pull d).pull r).graph := T.Y.rot_mem _
    rw [p,Shape.mem_conj,P.Y.mem_graph_of_bot P.bot] at m
    change T.Y.rot (d (r t)) = _
    rw [m]
    group

end ClosureComparison
end ReturnComparison.Gaussian
