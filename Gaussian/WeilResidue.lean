import Gaussian.WeilNegative

/-! Moving the prime in the literal Datum.Weil test and converting
between residue degree and rational degree. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Ideles
open QuaternionForms QuaternionForms.Weil QuaternionForms.Weil.Numbers
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate PlaceOf atPlace)
open RamanujanSelberg (Pl)
open LocalLanglandsTheory NumberField Filter Topology Function
open scoped Pointwise ComplexConjugate
open Parameters Realization
variable {W : Candidate} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
  {Z Y : Type} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
  [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
  {F : Frames Z} {G : Frames Y} {θ : Z →ₜ* W.W} {ψ : Y →ₜ* W.W}
  {p : Nat.Primes} {v : Pl K} {m d : ℕ} {x : Z} {σ : GQ} {a : Class K}

variable {f : ℕ}

theorem scaled_degree (e : v.asIdeal.absNorm = p.val ^ f) :
    Deg (F.datum.prime p x) v.asIdeal.absNorm σ (-(m : ℤ)) ↔
      Deg (F.datum.prime p x) p σ (-((f*m : ℕ) : ℤ)) := by
  have t := prime_over F.datum p x
  constructor
  · intro a
    refine ⟨0,f*m,by simp,fun z => ?_⟩
    simpa only [pow_zero,pow_one,pow_mul,← e] using
      clear_degree t.1 t.2 e a z
  · intro a
    refine ⟨0,m,by simp,fun z => ?_⟩
    simpa only [pow_zero,pow_one,e,pow_mul] using
      clear_degree t.1 t.2 (show p.val = p.val ^ 1 by simp) a z

theorem move_degree {q : ℕ} {j : ℤ} :
    Deg (F.datum.prime p x) q σ j ↔
      Deg (place (F.emb p)) q (F.π x * σ * (F.π x)⁻¹) j := by
  have t : F.π x • F.datum.prime p x = place (F.emb p) := by
    ext a
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    change F.π x • ((F.π x)⁻¹ • a) ∈ place (F.emb p) ↔ _
    rw [smul_inv_smul]
  rw [← t]
  refine ⟨fun r => deg_move r _,fun r => ?_⟩
  have b := deg_move r (F.π x)⁻¹
  rw [inv_smul_smul,show (F.π x)⁻¹ * (F.π x * σ * (F.π x)⁻¹) * ((F.π x)⁻¹)⁻¹ = σ by group] at b
  exact b

end WeilDescent
end ReturnComparison.Gaussian
