import Gaussian.ArchReadout
import Gaussian.DecodeWeil

/-! Convert the geometric local maps to the actual final Datum,
including its topology, signed degrees and archimedean convention. -/
noncomputable section
namespace ReturnComparison.Gaussian
open QuaternionForms GaussianFoundations GaussianFoundations.Laurent Function Topology Set
open LocalLanglandsTheory NumberField QuaternionForms.Weil QuaternionForms.Weil.Numbers
open scoped Pointwise ComplexConjugate
namespace Realization
variable {p : Nat.Primes} {σ : GQ} {n : ℤ}
  {ι : Qb →ₐ[ℚ] PadicAlgCl p}
  {Z : Type} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z]

structure Frames (Z : Type) [Group Z] [TopologicalSpace Z] where
  π : Z →ₜ* GQ
  onto : Surjective π
  adic : ∀ p : Nat.Primes, WeilGroup p × S3 →ₜ* Z
  real : WeilReal →ₜ* Z
  emb : ∀ p : Nat.Primes, Qb →ₐ[ℚ] PadicAlgCl p
  e : Qb →+* ℂ
  sees (p : Nat.Primes) (w a) : π (adic p (w,a)) = res (emb p) w
  trivial (u) : π (real (complexLine u)) = 1
  conjAt (a) : e (π (real jReal) a) = conj (e a)

namespace Frames
variable (F : Frames Z)

def datum : Datum where
  Z := Z
  gal := F.π.toMonoidHom
  onto := F.onto
  isOpen a := (Motives.GalQ.isOpen_apply a a).preimage F.π.continuous
  P p := place (F.emb p)
  max p := ⟨inferInstance,prime_mem (F.emb p)⟩
  w p g := F.adic p (decode (F.emb p) g,1)
  w_mul p g h _ _ a b := by rw [decode_mul a b,← map_mul]; simp
  w_gal p g _ a := (F.sees p _ 1).trans (decodes a).2
  w_cont p U h := by
    have m := ((F.adic p).continuous.comp (continuous_id.prodMk (continuous_const
      (y := (1 : S3))))).tendsto (1 : WeilGroup p)
    have l : F.adic p (1,1) = 1 := map_one _
    exact finite_control (F.emb p) (m.eventually (show ∀ᶠ x in 𝓝 (F.adic p (1,1)), x ∈ U by
      rwa [l]))
  s p := (F.adic p).toMonoidHom.comp
    ((MonoidHom.inr _ _).comp Lie.S3.equivSU2.symm.toMonoidHom)
  s_cont p := (F.adic p).continuous.comp (continuous_const.prodMk Lie.S3.equivSU2.symm.continuous)
  s_gal p c := (F.sees p 1 _).trans (map_one _)
  comm p g _ c _ := by
    change F.adic p (_,1) * F.adic p (1,_) = F.adic p (1,_) * F.adic p (_,1)
    rw [← map_mul,← map_mul]
    simp
  e := F.e
  ι := F.real.toMonoidHom.comp complexLine
  ι_cont := F.real.continuous.comp complex_cont
  ι_gal := F.trivial
  j := F.real jReal
  j_sq := (map_mul _ _ _).symm.trans (congrArg F.real j_sq)
  j_conj u v h := (map_mul _ _ _).symm.trans ((congrArg F.real (j_conj u v h)).trans (map_mul _ _ _))
  j_gal := F.conjAt

end Frames
end Realization
end ReturnComparison.Gaussian
