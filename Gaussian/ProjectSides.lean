import Gaussian.ProjectTransfer

noncomputable section
namespace ReturnComparison.Gaussian
namespace Reduction
open GeneralLinearForms.Unique GaussianFoundations Function Set Filter Topology
open LocalLanglandsTheory Parameters Spectrum
open GaussianFoundations.Motives (GalQ)
open WeilDescent WeilDescent.Native
open scoped Classical
variable {D D' : LocalLanglandsTheory.Datum} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
  {A B : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
open Twisted
namespace Map
variable (f : Map D B) {u : positive (fieldGroup D i)} {v : positive (fieldGroup D' i)}
  {e : f.datum.Z ≃ₜ* D'.Z}

theorem right (r : UniformLifts u v) {g : Map D' A} {y : positive (fieldGroup g.datum i)}
    (b : ∀ z, y.val (g.field i z) = v.val z) : UniformLifts u y := by
  filter_upwards [r] with p h s q d e m n
  obtain ⟨e,rfl⟩ := g.surj e
  have e' : D'.prime s.p e = s.P := (g.below e _).symm.trans n
  have k : s.lift (g.π e) n = g.field i (s.lift e e') :=
    Subtype.ext (g.local_map _ _ _ _)
  rw [k,b]
  exact h s q d e m e'

theorem flip (r : UniformLifts u v) : UniformLifts v u := by
  filter_upwards [r] with _ t s q x z h k
  exact (t s q z x k h).symm

theorem back {e : D.Z ≃ₜ* D'.Z} (t : RationalRead e) :
    RationalRead (D := D') (D' := D) e.symm := by
  rintro _ ⟨n,ρ,rfl⟩
  let δ := ρ.comp (⟨e.toMonoidHom,e.continuous⟩ : D.Z →ₜ* D'.Z)
  filter_upwards [t (tr δ) ⟨n,δ,rfl⟩] with p h s k
  have x : tr ρ (e (s.value D).val) = tr ρ (e (e.symm (s.value D').val)) := h s k
  rw [e.apply_symm_apply] at x
  exact x.symm

variable (g : Map D' A) {w : f.datum.Z ≃ₜ* g.datum.Z}

theorem compare_one (p : IsOpenMap f.π) (q : IsOpenMap g.π) (o : IsOpenMap D.gal)
    (h : CompleteTests D) (l : ∀ x, g.datum.gal (w x) = f.datum.gal x)
    (t : RationalRead w) (r : UniformLifts u v)
    (b : ∀ z, g.field i z = 1 → v.val z = v.val 1)
    (x : fieldGroup D i) (y : fieldGroup D' i) (k : w (f.π x) = g.π y) :
    u.val x = v.val y := by
  obtain ⟨τ,j⟩ := (char_iff _ (g.open_field i q) (g.onto_field i) v).mp b
  exact (f.one_side l p o h t (right r j) x).trans
    ((congrArg τ.val (Subtype.ext k)).trans (j y))

end Map
end Reduction
end ReturnComparison.Gaussian
