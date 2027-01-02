import Gaussian.ScalarFactors
import Gaussian.ScalarHom
import Gaussian.Generator

/-! The packet is formed before the two matrix representations are applied. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Lin.Sub
open ShtukaTheory ShtukaTheory.ModelOverPrimes
open Filter Scalars
open scoped Classical
namespace ScalarActions
variable {L : Lin} [World L] {A B : Zones L} {f g : L.Map Unit Unit}
    {U V W : L.Div} {x y : Qbar} {a b : ℕ → Qbar}

open NumberField MulAction Polynomial

def support (z : 𝓞 Qbar) := (integral_orbit_finite z).toFinset

theorem support_iff (z w : 𝓞 Qbar) :
    w ∈ support z ↔ ∃ σ : GalQ, σ • z = w :=
  (integral_orbit_finite z).mem_toFinset

def poly (z : 𝓞 Qbar) := Sylvester.packet powers (support z)

def readD (D : ℕ) : ringSeq →+* Qbar where
  toFun u := u.val D
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem fixed (z : 𝓞 Qbar) (D : ℕ) (σ : GalQ) :
    ((poly z).map (readD D)).map σ.toRingEquiv.toRingHom =
      (poly z).map (readD D) := by
  simp only [poly,Sylvester.packet,Polynomial.map_prod,Polynomial.map_sub,
    Polynomial.map_X,Polynomial.map_C]
  apply Finset.prod_bij (fun w _ => σ • w)
  · intro w hw
    obtain ⟨τ,rfl⟩ := (support_iff z w).mp hw
    exact (support_iff z _).mpr ⟨σ*τ,mul_smul ..⟩
  · exact fun _ _ _ _ h => MulAction.injective σ h
  · intro w hw
    obtain ⟨τ,rfl⟩ := (support_iff z w).mp hw
    exact ⟨σ⁻¹ • (τ • z),(support_iff _ _).mpr ⟨σ⁻¹*τ,mul_smul ..⟩,smul_inv_smul ..⟩
  · intro w _
    change X - C (σ (w.val ^ (D ^ 2))) = X - C ((σ w.val) ^ (D ^ 2))
    rw [map_pow]

theorem integer_coeff (z : 𝓞 Qbar) (j D : ℕ) :
    ∃ k : ℤ, ((poly z).coeff j).val D = k := by
  have r (σ : GalQ) := congrArg (fun p : Qbar[X] => p.coeff j) (fixed z D σ)
  simp only [Polynomial.coeff_map] at r
  have n : Moderate ((poly z).coeff j).val := ((poly z).coeff j).property
  apply (n.alg D).exists_int_iff_exists_rat.mp
  obtain ⟨q,h⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed
    (((poly z).coeff j).val D)).mpr r
  exact ⟨q,h.symm⟩

end ScalarActions
end ReturnComparison.Gaussian
