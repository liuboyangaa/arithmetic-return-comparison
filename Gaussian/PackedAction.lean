import GaussianModel.Foundations.Slopes.Packing
import GaussianModel.Foundations.Motives.Readings.Splitting.Endomorphisms

/-! Extract genuine endomorphisms of one free slot from the
packing property. The entire calculation takes place in the original
relational calculus. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Lin.Sub
open GaussianFoundations.Lin.Map
open Function Set
namespace MatrixObstruction
abbrev Two := Unit ⊕ Unit
abbrev Op (L : Lin) := L.Map Unit Unit
variable {L : Lin} {S : Set Site} {ι : Type} [Finite ι]
    {Φ : L.Sub (Two ⊕ Unit)} {Q : L.Sub Unit}
    {x : Two → L.M} {y : Unit → L.M}

def Acts (A : Mat Two Two) (Q : L.Sub Unit) : Prop :=
  ∀ x ∈ Q.pow Two, A.app x ∈ Q.pow Two

theorem packed_action {A : Mat Two Two} (h : Packs Φ Q) (k : Acts A Q) :
    ∃ f : Op L, (∀ {P : Class L}, P Φ → P f.graph) ∧
      ∀ x y, Φ.Rel x y → Φ.Rel (A.app x) (f y) := by
  let R := Φ.relComp ((relOfMat A).relComp Φ.relSymm)
  have spec (y z) : R.Rel y z ↔ ∃ x, Φ.Rel x y ∧ Φ.Rel (A.app x) z := by
    simp [R]
  have tot (y : Unit → L.M) : ∃ z, R.Rel y z := by
    obtain ⟨x,m⟩ := h.target y
    obtain ⟨z,n⟩ := (h.source _).mpr (k x ((h.source _).mp ⟨y,m⟩))
    exact ⟨z,(spec y z).mpr ⟨x,m,n⟩⟩
  choose f e using tot
  have uniq {y z z'} (m : R.Rel y z) (n : R.Rel y z') : z = z' := by
    obtain ⟨x,t,a⟩ := (spec _ _).mp m
    obtain ⟨x',t',b⟩ := (spec _ _).mp n
    obtain rfl := (h.eq_iff t t').mpr rfl
    exact (h.eq_iff a b).mp rfl
  let g : Op L := ⟨f,R,fun y z => ⟨fun t => uniq (e y) t,fun m => m ▸ e y⟩⟩
  have ge : g.graph = R := rel_ext fun a b => rel_graph.trans
    ⟨fun m => m ▸ e a,fun t => uniq (e a) t⟩
  refine ⟨g,fun {P} m => ?_,fun x y l => ?_⟩
  · rw [ge]
    exact P.relComp m (P.relComp P.relOfMat (P.relSymm m))
  obtain ⟨u,n,a⟩ := (spec _ _).mp (e y)
  obtain rfl := (h.eq_iff l n).mpr rfl
  exact a

end MatrixObstruction

end ReturnComparison.Gaussian
