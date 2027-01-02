import Gaussian.MixedPreserves
import Gaussian.JointRecover

noncomputable section
namespace ReturnComparison.Gaussian
namespace MixedMoments
open GeneralLinearForms.Unique GaussianFoundations Function Set Filter
open GaussianFoundations.Motives (GalQ)
open Parameters
open scoped Classical
variable {A B : Cpt} {P : Type} {F : P → A → Prop} {G : P → B → Prop}
    {π : A →ₜ* GalQ} {ρ : B →ₜ* GalQ}

open JointDiagrams

theorem recognises {X : Type} [Group X]
    (a : Alike F G) (o : Over π) (p : Over ρ) (z : GaloisTests F G π ρ)
    (r : X →* A) (i : A →* X) (b : ∀ x, r (i x) = x) (v : X → B)
    (l : ∀ x, π (r x) = ρ (v x))
    (d : Exact (fun j : Probe F G => j.left ∘ r) Probe.right v) :
    ∃ w, CentralKernel.Preserves F G π ρ w ∧ ∀ x, v x = w (r x) := by
  have s := OpenGroups.same_theory _ A B { G := GalQ } _ _ _ _ WeilDescent.galQ_generic o p a z
  obtain ⟨c,k⟩ := on_kernel s
  have t (j : Probe F G) : j.left 1 = j.right 1 := by simpa using k j 1
  obtain ⟨w,h,g⟩ := recover (a := r) i b t (detect_right a) d
  have m (x : A) : ρ (w x) = π x := by
    have u := l (i x)
    rw [g,b] at u
    exact u.symm
  have u (j : Probe F G) := continuous_char j.left_char
  have j (j : Probe F G) := continuous_char j.right_char
  have q := automatic u j h (detect_right a)
  have : CompactSpace (componentMapKernel ρ) := isCompact_iff_compactSpace.mp
    (isClosed_eq ρ.continuous (continuous_const (y := 1))).isCompact
  have x := onto (π := π.toMonoidHom) (ρ := ρ.toMonoidHom)
    j (detect_right a) o.1 q m h c k
  let e := MulEquiv.ofBijective w ⟨inject h (detect_left a),x⟩
  let f := ContinuousMulEquiv.mk' (e.toEquiv.toHomeomorphOfContinuousClosed q q.isClosedMap)
    (map_mul e)
  refine ⟨f,⟨fun x => (m x).symm,?_⟩,g⟩
  intro H _ _ _ _ μ
  filter_upwards [s.classes.2.2 H μ] with i o x y t c d r
  exact o _ _ _ c d (r ▸ probe_rel (e := f) h x)

end MixedMoments
end ReturnComparison.Gaussian
