import Gaussian.ProjectClock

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
open GaussianFoundations.Motives 
variable (S : Parameters.Clock D A) (N : Subgroup A) [N.Normal]
  (h : ∀ x ∈ N, S.γ x = 1)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
variable {W : Candidate} (φ : D.Z →ₜ* W.W)
    (k : ∀ x ∈ N, φ (sec S x) = 1)

/-- A continuous factorization through the whole topological quotient.
It is specified on representatives, so it keeps the prescribed Weil map. -/
def factor : (reduce S N h).datum.Z →ₜ* W.W := by
  let a : Parameters.Time →ₜ* W.W :=
    ⟨φ.toMonoidHom.comp (S.f.symm.toMonoidHom.comp (MonoidHom.inl _ _)),
      φ.continuous.comp (S.f.symm.continuous.comp (continuous_id.prodMk continuous_const))⟩
  let b : A ⧸ N →ₜ* W.W := lower N (φ.comp (sec S)) k
  refine (show Parameters.Time × (A ⧸ N) →ₜ* W.W from
    ⟨{ toFun := fun z => a z.1 * b z.2, map_one' := ?_, map_mul' := ?_ },?_⟩)
  · simp
  · rintro ⟨s,x⟩ ⟨t,y⟩
    obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨v,rfl⟩ := QuotientGroup.mk_surjective y
    change a (s*t) * b (_ * _) = a s * b _ * (a t * b _)
    rw [map_mul,map_mul]
    have e : a t * b (QuotientGroup.mk u) = b (QuotientGroup.mk u) * a t := by
      change φ (S.f.symm (t,1)) * φ (S.f.symm (1,u)) =
        φ (S.f.symm (1,u)) * φ (S.f.symm (t,1))
      rw [← map_mul,← map_mul,← map_mul,← map_mul]
      simp
    simp only [mul_assoc]
    rw [← mul_assoc (a t),e,mul_assoc]
  · exact (a.continuous.comp continuous_fst).mul (b.continuous.comp continuous_snd)

theorem factor_value (x : D.Z) : factor S N h φ k ((reduce S N h).π x) = φ x := by
  change φ (S.f.symm ((S.f x).1,1)) * φ (S.f.symm (1,(S.f x).2)) = φ x
  rw [← map_mul,← map_mul]
  simp

theorem factor_onto (u : Surjective φ) : Surjective (factor S N h φ k) := by
  intro y
  obtain ⟨x,rfl⟩ := u y
  exact ⟨_,factor_value S N h φ k x⟩

theorem factor_gal (a : ∀ z, W.gal (φ z) = D.gal z) :
    ∀ z, W.gal (factor S N h φ k z) = (reduce S N h).datum.gal z := by
  intro y
  obtain ⟨x,rfl⟩ := (reduce S N h).surj y
  rw [factor_value,a,Map.gal]

end Reduction
end ReturnComparison.Gaussian
