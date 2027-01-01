import Gaussian.AlignedPlaces
import Gaussian.Ambiguity

/-! The weak residue law removes the global conjugacy freedom of
a scalar comparison, even when neither model is known to be exact. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Lin.Sub
open GaussianFoundations.Places
open GaussianFoundations.Motives (ordAt HasOrder ae_ordAt ordAt_add ordAt_inf eq_of_ae_place continuous_ordAt)
open ShtukaTheory ShtukaTheory.ModelOverPrimes
open Filter MeasureTheory Topology
open scoped ENNReal
namespace Scalars
variable {L : Lin} [World L] {A B : Zones L} {f g : L.Map Unit Unit} {U V : L.Div}
variable [Sheaves L] [Places L] {w : L.Place} {u v : AlgebraicPrime}
variable {M : Mx A} {N : Mx B} {a : GalQ}
variable {Z : Flow} {γ δ : Z →ₜ* GalQ} {c : GaussianFoundations.Curve L Z}
open GaussianFoundations.Integers (placesOver)

def twisted (γ : Z →ₜ* GalQ) (a : GalQ) : Z →ₜ* GalQ where
  toFun z := a * γ z * a⁻¹
  map_one' := by simp
  map_mul' := by intro z t; simp [mul_assoc]
  continuous_toFun := by fun_prop

theorem twisted_eq (γ : Z →ₜ* GalQ) (a : GalQ) (z : Z) :
    twisted γ a z * a = a * γ z := by
  change a * γ z * a⁻¹ * a = _
  simp [mul_assoc]

theorem aligned_tied (e : Aligned M N a) (h : Tied A c γ) : Tied B c (twisted γ a) := by
  have f := conjugate_matches h.isMatch (twisted_eq γ a)
  refine ⟨f,matches_onto f,fun p t => (aligned_order e p).symm.trans (h.ord_eq p t),fun p t => ?_⟩
  rw [← aligned_measure e p]
  filter_upwards [ae_mark A p,h.frob p t] with y s k l sl z r time
  obtain ⟨σ,n,i⟩ := k _ ((s _).mpr rfl) z r time
  have b := aligned_selects e ((s _).mpr rfl) sl
  refine ⟨_,b ▸ n.conj a,?_⟩
  have m := (Motives.inertia_normal p).conj_mem _ i a
  change (a * σ * a⁻¹)⁻¹ * (a * γ z * a⁻¹) ∈ _
  convert m using 1
  group

theorem aligned_projection (e : Aligned M N a) (h : Tied A c γ) (k : Tied B c δ) :
    ∀ z, δ z * a = a * γ z := by
  rw [tied_unique k (aligned_tied e h)]
  exact twisted_eq γ a

theorem aligned_identity (e : Aligned M N a) (h : Tied A c γ) (k : Tied B c γ) :
    a = 1 :=
  (projection_unique h.isMatch h.isMatch).unique
    (aligned_projection e h k) (fun _ => by simp)

end Scalars
end ReturnComparison.Gaussian
