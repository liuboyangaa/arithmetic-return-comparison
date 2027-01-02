import Gaussian.MixedProbes

noncomputable section
namespace ReturnComparison.Gaussian
namespace MixedMoments
open GeneralLinearForms.Unique GaussianFoundations Function Set Filter
open GaussianFoundations.Motives (GalQ)
open Parameters
open scoped Classical
variable {A B : Cpt} {P : Type} {F : P → A → Prop} {G : P → B → Prop}
    {π : A →ₜ* GalQ} {ρ : B →ₜ* GalQ}

def GaloisTests (F : P → A → Prop) (G : P → B → Prop) (π : A →ₜ* GalQ)
    (ρ : B →ₜ* GalQ) : Prop :=
  ∀ f : GalQ → ℂ, IsUnitaryRepCharacter f →
    SameFrobeniusEigenvalues F G (f ∘ π) (f ∘ ρ)

theorem conjugate (z : GaloisTests F G π ρ) (x : A) (y : B)
    (m : ∀ j : Probe F G, j.left x = j.right y) : IsConj (π x) (ρ y) := by
  apply (s_char { G := GalQ }).2.2.1
  rintro _ ⟨d,σ,rfl⟩
  exact m ⟨_,_,⟨d,σ.comp π,rfl⟩,⟨d,σ.comp ρ,rfl⟩,z _ ⟨d,σ,rfl⟩⟩

theorem on_kernel (s : Same F G π ρ) :
    ∃ b : componentMapKernel π ≃ₜ* componentMapKernel ρ,
      ∀ (j : Probe F G) (x : componentMapKernel π), j.left x.val = j.right (b x).val := by
  obtain ⟨S,Φ,h,_,⟨i,b,k⟩,_⟩ := s.aligned
  refine ⟨b,fun j x => ?_⟩
  have r : Rel F G x.val (b x).val :=
    h _ _ (i (x.val,(b x).val) ((k _).mpr ⟨x,rfl⟩))
  simpa only [pow_one] using r _ _ j.left_char j.right_char j.twin 1

theorem probe_rel {e : A ≃ₜ* B} (k : ∀ (j : Probe F G) x, j.left x = j.right (e x))
    (x : A) : Rel F G x (e x) := by
  intro f g u v t n
  rw [← map_pow]
  exact k ⟨f,g,u,v,t⟩ _

end MixedMoments
end ReturnComparison.Gaussian
