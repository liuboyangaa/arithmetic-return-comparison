import Gaussian.Cover

/-! Turn the reconstructed projection into a genuine arithmetic quotient
of the original cover. The quotient homomorphism is fixed throughout. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory Filter Topology LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Integers
open GaussianFoundations.Motives.GaloisCurveConstruction
open Maass.Legs (CoverPoint)

variable {L : Lin} [World L] [Integers.Large L]
  {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {γ : Z →ₜ* GalQ}

theorem cover_onto (k : CoversGal N γ) : Function.Surjective γ := by
  obtain ⟨_, _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  exact matches_onto (matches_of_cover R k)

def coverQuotient (k : CoversGal N γ) : Motives.Onto Z (.prod GalQ) where
  hom := ContinuousMonoidHom.prod ⟨Z.posHom, Z.continuous_pos⟩ γ
  pos_hom _ := rfl
  surjective y := by
    obtain ⟨z, e⟩ := cover_onto k (Flow.snd GalQ y)
    let t := (Flow.prod GalQ).pos y - Z.pos z
    have a : γ (Z.real t) = 1 := by simp
    exact ⟨Z.real t * z, Flow.prod_ext (show Z.pos _ = _ by simp [t, Z.pos_mul])
      (show γ _ = _ by rw [map_mul, a, one_mul, e])⟩

theorem true_cover [Sheaves L] [Places L] (k : CoversGal N γ) :
    ∃ M : Cover Θ (.prod GalQ), Restricts N M (coverQuotient k) ∧ Motives.TrueFrobenius M := by
  obtain ⟨M, r⟩ := exists_quotient N (coverQuotient k)
  refine ⟨M, r, fun U o => ?_⟩
  obtain ⟨K, _, _, le⟩ := Motives.GalQ.exists_field o
  have a := K.fixingSubgroup_isOpen.mem_nhds (one_mem _)
  obtain ⟨Y, q, lie, small⟩ := exists_lie_hom (γ.continuous.tendsto' 1 1 (map_one γ) a)
  filter_upwards [likely_hasLength N, tendsto_fst_likely.eventually (k _ a),
    tendsto_fst_likely.eventually (LanglandsGroupTheory.eventually_unramified N
      q.toContinuousMonoidHom lie)] with x len test un
  obtain ⟨z, m, pos⟩ := len.mem
  obtain ⟨σ, h, near⟩ := test z ⟨pos, _, _, CoverPoint.place N x.2, m, len⟩
  refine ⟨σ, h, fun y i e => ?_⟩
  obtain ⟨u, mu, rfl⟩ := r.lift i
  change Z.pos u = Real.log x.1 at e
  have b := small (z⁻¹ * u) (un _ len _ (mul_mem (inv_mem m) mu) (by simp [pos, e]))
  change γ (z⁻¹ * u) ∈ K.fixingSubgroup at b
  change σ⁻¹ * γ u ∈ U
  apply le
  simpa only [SetLike.mem_coe, map_mul, map_inv, mul_assoc, mul_inv_cancel_left] using
    K.fixingSubgroup.mul_mem near b

end ReturnComparison.Gaussian
