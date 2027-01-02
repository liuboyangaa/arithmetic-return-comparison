import Gaussian.MixedAlignment

noncomputable section
namespace ReturnComparison.Gaussian
namespace MixedMoments
open GeneralLinearForms.Unique GaussianFoundations Function Set Filter
open GaussianFoundations.Motives (GalQ)
open Parameters
open scoped Classical
variable {A B : Cpt} {P : Type} {F : P → A → Prop} {G : P → B → Prop}
    {π : A →ₜ* GalQ} {ρ : B →ₜ* GalQ}

theorem preserves [Nonempty P] (a : Alike F G) (o : Over π) (p : Over ρ)
    (z : GaloisTests F G π ρ) (m : Spectra F G) :
    ∃ w, CentralKernel.Preserves F G π ρ w := by
  have s := OpenGroups.same_theory _ A B { G := GalQ } _ _ _ _ WeilDescent.galQ_generic o p a z
  obtain ⟨b,k⟩ := on_kernel s
  have : CompactSpace (componentMapKernel ρ) := isCompact_iff_compactSpace.mp
    (isClosed_eq ρ.continuous (continuous_const (y := 1))).isCompact
  obtain ⟨w,h,r⟩ := gives_equiv (p := Probe.left (F := F) (G := G)) (q := Probe.right)
    (π := π.toMonoidHom) (ρ := ρ.toMonoidHom)
    (fun j => continuous_char j.left_char) (fun j => continuous_char j.right_char)
    (detect_left a) (detect_right a) o.1 p.1 (conjugate z) WreathRigidity.galois_markers
    (fun j => char_invariant j.right_char) b k (rich a.1.1) m
  refine ⟨w,fun x => (h x).symm,?_⟩
  intro H _ _ _ _ l
  filter_upwards [s.classes.2.2 H l] with i u x y t c d e
  exact u _ _ _ c d (e ▸ probe_rel r x)

end MixedMoments
end ReturnComparison.Gaussian
