import Gaussian.PinLift
import Gaussian.AllFinite

/-! The full real Weil embedding is intrinsic up to time-zero
conjugacy. No real automorphism is left over. -/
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


theorem real_factor {d : P.M.G ≃ₜ* T.M.G} {x : T.M.G}
    {w : T.M.G ≃ₜ* WeilReal} {z : P.M.G ≃ₜ* WeilReal}
    (h : ∀ v, (w v).1.1 = T.Y.u v) (l : ∀ v, (z v).1.1 = P.Y.u v)
    (u : QuaternionForms.pos x = 0)
    (e : ∀ s, T.Y.rot (d s) = T.Y.rot x * P.Y.rot s * (T.Y.rot x)⁻¹)
    (p : ∀ s, QuaternionForms.pos (d s) = QuaternionForms.pos s) (s) :
    d s * x = x * w.symm (z s) := by
  apply w.injective
  rw [map_mul,map_mul,w.apply_symm_apply]
  apply Subtype.ext
  apply Units.ext
  change (w (d s)).1.1 * (w x).1.1 = (w x).1.1 * (z s).1.1
  rw [h,h,l,Shape.u,Shape.u,Shape.u,e,p,u,zero_div,Real.exp_zero,one_smul,
    smul_mul_assoc,mul_smul_comm,← Metric.unitSphere.coe_mul,
    ← Metric.unitSphere.coe_mul,inv_mul_cancel_right]

omit [CompactSpace G] in
theorem all_real [α.Integral] (b : β.Extends α i (.fst _ G))
    (ho : o.IsOver none) (ho' : o'.IsOver none)
    (U : Translations.Embedding β i T) (V : Translations.Embedding β i P)
    (inj : Injective V.ι)
    (ht : T.Y.image (QuaternionForms.inertia _) = pin)
    (hp : P.Y.image (QuaternionForms.inertia _) = pin)
    {w : T.M.G ≃ₜ* WeilReal} {z : P.M.G ≃ₜ* WeilReal}
    (h : ∀ v, (w v).1.1 = T.Y.u v) (l : ∀ v, (z v).1.1 = P.Y.u v) :
    ∃ y : Flow.line × G, y.1 = 1 ∧ ∀ t, V.ι (z.symm t) * y = y * U.ι (w.symm t) := by
  obtain ⟨d,g,a,eg,m⟩ := change_all b ho ho' U V inj
  obtain ⟨x,u,rfl⟩ := pin_lift d ht hp (fun v => (m v).2.1) (fun v => (m v).2.2)
  have k := real_factor (d := d) h l u (fun v => (m v).2.1) (fun v => (m v).2.2)
  refine ⟨g * U.ι x,?_,fun t => ?_⟩
  · apply line_injective
    rw [Prod.fst_mul,eg,one_mul,U.fst]
    exact (T.M.π.pos_map x).trans u
  rw [← mul_assoc,(m _).1,mul_assoc,mul_assoc g,← map_mul,← map_mul,k,z.apply_symm_apply]

end ClosureComparison
end ReturnComparison.Gaussian
