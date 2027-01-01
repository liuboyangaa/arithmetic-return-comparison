import Gaussian.WeilSection

/-! Refine the ambiguity of comparisons preserving the fixed projections. -/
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
open GeneralLinearForms.Unique (Isogenous componentMapKernel Der)
variable {A B : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]

variable {D D' : LocalLanglandsTheory.Datum}
  (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
  {w v : A ≃ₜ* B} {φ : D.Z →ₜ* W.W} {φ' : D'.Z →ₜ* W.W}

omit [IsTopologicalGroup B] [IsTopologicalGroup A] in
theorem lifts_conjugate {g : A} (r : ∀ x, v x = w (g*x*g⁻¹)) (z : D.Z) :
    S.lift T v z = S.lift T w (sec S g * z * (sec S g)⁻¹) := by
  apply T.f.injective
  rw [S.lifted,S.lifted,map_mul S.f,map_mul S.f,map_inv S.f,sec_val]
  simp only [Prod.fst_mul,Prod.fst_inv,Prod.snd_mul,Prod.snd_inv,one_mul,inv_one,mul_one,r]

omit [IsTopologicalGroup B] [IsTopologicalGroup A] in
theorem ambiguity [CompactSpace A] (h : W.IsWeil)
    (q : Surjective φ) (l : ∀ z, W.gal (φ z) = D.gal z)
    (s : ∀ z, φ' (S.lift T w z) = φ z) (t : ∀ z, φ' (S.lift T v z) = φ z)
    {g : A} (m : g ∈ componentMapKernel S.γ) (r : ∀ x, v x = w (g*x*g⁻¹)) :
    φ (sec S g) = 1 := by
  have j : W.gal (φ (sec S g)) = 1 := by rw [l,← S.gal,sec_val];exact m
  refine compact_center h j (fun y => ?_) (compact_weight h (φ.comp (sec S)) g)
  obtain ⟨z,rfl⟩ := q y
  have b := t z
  rw [lifts_conjugate S T r,s,map_mul,map_mul,map_inv] at b
  exact (mul_inv_eq_iff_eq_mul.mp b).symm

end WeilDescent
end ReturnComparison.Gaussian
