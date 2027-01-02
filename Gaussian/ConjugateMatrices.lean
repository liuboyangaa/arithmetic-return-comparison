import Gaussian.MarkedSizes

noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Lin.Sub
open ShtukaTheory ShtukaTheory.ModelOverPrimes
open Filter Scalars
open scoped Classical
namespace ScalarActions
variable {L : Lin} [World L] {A B : Zones L} {f g : L.Map Unit Unit}
    {U V W : L.Div} {x y : Qbar} {a b : ℕ → Qbar}

def pull (σ : GalQ) : Big →+* Big where
  toFun a D := σ.symm.toRingEquiv.toRingHom.mapMatrix (a D)
  map_zero' := funext fun _ => map_zero _
  map_one' := funext fun _ => map_one _
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

theorem pull_size (σ : GalQ) {a : Big} {u} (h : a.SizeLe u) :
    (pull σ a).SizeLe (u ∘ relabel (fun _ => σ)) := by
  obtain ⟨K,_,k⟩ := h.field
  obtain ⟨S,s⟩ := h.integral
  refine ⟨relabel_simple _ h.simple,⟨K.map σ.symm.toAlgHom,inferInstance,?_⟩,
    ⟨S,?_⟩,fun v ε e => ?_⟩
  · filter_upwards [k] with D d
    intro i j
    exact ⟨_,d i j,rfl⟩
  · filter_upwards [s] with D d
    exact fun v t i j => d (σ • v) t i j
  · exact h.le (σ • v) ε e

theorem pull_admissible (σ : GalQ) {a : Big} (h : a.Admissible) :
    (pull σ a).Admissible := by
  obtain ⟨_,k⟩ := h
  exact ⟨_,pull_size σ k⟩

def rationalEntries (a : Big) : Prop :=
  ∀ D i j, ∃ q : ℚ, a D i j = q

theorem pull_rational (σ : GalQ) {a : Big} (h : rationalEntries a) :
    pull σ a = a := by
  funext D
  ext i j
  change σ.symm (a D i j) = a D i j
  obtain ⟨q,d⟩ := h D i j
  rw [d,map_ratCast]

end ScalarActions
end ReturnComparison.Gaussian
