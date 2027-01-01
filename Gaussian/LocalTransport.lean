import Gaussian.FramePrimes

/-! Change of lifts at every rational prime. The decoded local Weil
element does not change. -/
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

namespace Relates
variable (A : Relates F B)

variable {K : Type} [Field K] [NumberField K] {ε : K →+* Qb}
  {v : RamanujanSelberg.Pl K} {x : Z} {i : ℤ}

omit [IsTopologicalGroup Y] in
theorem invariant_decode (k : F.datum.Weil ε v p x σ i) :
    decode (B.emb p) (B.π (A.r p * A.q x) * σ * (B.π (A.r p * A.q x))⁻¹) =
    decode (F.emb p) (F.π x * σ * (F.π x)⁻¹) := by
  let w := decode (F.emb p) (F.π x * σ * (F.π x)⁻¹)
  have e : res (F.emb p) w = F.π x * σ * (F.π x)⁻¹ := (decodes (change_degree k)).2
  have h : B.π (A.r p * A.q x) * σ * (B.π (A.r p * A.q x))⁻¹ = res (B.emb p) w := by
    rw [map_mul,A.lies,← mul_left_inj (B.π (A.r p)),← A.padic,e]
    group
  rw [h,decode_res]

theorem local_eq (k : F.datum.Weil ε v p x σ i) (c : SU2) :
    A.q (F.datum.loc p x σ c) = B.datum.loc p (A.r p * A.q x) σ c := by
  let a := GaussianFoundations.Lie.S3.equivSU2.symm c
  change A.q (x⁻¹ * (F.adic p (decode (F.emb p) (F.π x * σ * (F.π x)⁻¹),1) *
    F.adic p (1,a)) * x) = (A.r p * A.q x)⁻¹ * (B.adic p (decode (B.emb p)
    (B.π (A.r p * A.q x) * σ * (B.π (A.r p * A.q x))⁻¹),1) * B.adic p (1,a)) *
    (A.r p * A.q x)
  have m (t) : A.q (F.adic p t) = (A.r p)⁻¹ * (B.adic p t * A.r p) := by
    rw [← A.finite,inv_mul_cancel_left]
  rw [A.invariant_decode k,map_mul,map_mul,map_mul,map_inv,m,m]
  group

def similar : Similar F.datum B.datum where
  q := A.q
  lies := A.lies
  r := A.r
  prime := A.prime
  loc c _ h := A.local_eq h c
  b := A.b
  line u := A.arch (complexLine u)
  real := A.arch jReal

end Relates
end Realization

end ReturnComparison.Gaussian
