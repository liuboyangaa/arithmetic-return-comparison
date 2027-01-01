import Gaussian.GeometryFrames
import Gaussian.Similar

/-! A conjugacy of local homomorphisms automatically transports
the selected ideal and every Weil input, with the same translation. -/
noncomputable section
namespace ReturnComparison.Gaussian
open QuaternionForms GaussianFoundations GaussianFoundations.Laurent Function Topology Set
open LocalLanglandsTheory NumberField QuaternionForms.Weil QuaternionForms.Weil.Numbers
open scoped Pointwise ComplexConjugate
namespace Realization
variable {p : Nat.Primes} {σ : GQ} {n : ℤ}
  {ι : Qb →ₐ[ℚ] PadicAlgCl p}
  {Z : Type} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
open ReturnComparison.Gaussian.Parameters ShtukaTheory

variable {Y : Type} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    {F : Frames Z} {B : Frames Y}

structure Relates {Z Y : Type} [Group Z] [TopologicalSpace Z] [Group Y] [TopologicalSpace Y]
    (F : Frames Z) (B : Frames Y) where
  q : Z ≃ₜ* Y
  lies (x) : B.π (q x) = F.π x
  r : Nat.Primes → Y
  finite (p t) : r p * q (F.adic p t) = B.adic p t * r p
  b : Y
  arch (t) : b * q (F.real t) = B.real t * b

namespace Relates
variable (A : Relates F B)

omit [IsTopologicalGroup Z] [IsTopologicalGroup Y] in
theorem padic (p : Nat.Primes) (w : WeilGroup p) :
    B.π (A.r p) * res (F.emb p) w = res (B.emb p) w * B.π (A.r p) := by
  have l := congrArg B.π (A.finite p (w,1))
  rw [map_mul,map_mul,A.lies,F.sees,B.sees] at l
  exact l

omit [IsTopologicalGroup Z] [IsTopologicalGroup Y] in
theorem mark (p : Nat.Primes) :
    B.π (A.r p) • padicMark (F.emb p) = padicMark (B.emb p) := by
  obtain ⟨w,h⟩ := QuaternionForms.Local.deg_surjective (p := p) 1
  have l : res (B.emb p) w ≠ 1 := by
    intro k
    have m := (map_eq_one_iff _ (res_inj _)).mp k
    simp [m,WeilGroup.deg] at h
  apply fixed_unique l _ (fixed_res _ w)
  rw [← mul_smul,← A.padic,mul_smul,fixed_res]

theorem prime (p : Nat.Primes) (x : Z) :
    F.datum.prime p x = B.datum.prime p (A.r p * A.q x) := by
  ext z
  change F.π x • z ∈ place (F.emb p) ↔ B.π (A.r p * A.q x) • z ∈ place (B.emb p)
  rw [map_mul,A.lies,mul_smul,mem_place,mem_place,← padic_abs,← padic_abs,← A.mark,
    AlgebraicPrime.smul_abs]
  change _ ↔ (padicMark (F.emb p)).abs ((B.π (A.r p))⁻¹
    (B.π (A.r p) (F.π x (z : Qb)))) < 1
  simp

end Relates
end Realization

end ReturnComparison.Gaussian
