import Gaussian.TransferAtom

/-! Schur over noncompact sources for indecomposable positive
characters. Factor into the compact centralizer of each central
element separately. Density of Frobenius is not used. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GeneralLinearForms.Unique GaussianFoundations NumberField Function LocalLanglandsTheory Filter
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open Parameters Spectrum
open ModelCorollaries.Statement (Rep)
open scoped Classical
variable {W : Candidate} {D D' : LocalLanglandsTheory.Datum} {A B : Cpt}
  (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
  {φ : D.Z →ₜ* W.W} {n d : ℕ}
  {G : Type} [Group G] [TopologicalSpace G]

attribute [local instance] Spectrum.unitary_compact

theorem atom_schur (ρ : Rep G n) (a : Atom (of_rep ρ)) (x : G)
    (l : ∀ y, y*x = x*y) : 0 < n ∧ ∃ c : ℂ, (ρ x).val = c • 1 := by
  let H := Subgroup.centralizer ({ρ x} : Set (U n))
  have k : IsClosed (H : Set (U n)) := Set.isClosed_centralizer _
  let B := Cpt.sub { G := U n } H k
  have t (g : G) : ρ g ∈ H := Subgroup.mem_centralizer_singleton_iff.mpr
    (by rw [← map_mul,← map_mul,l])
  let f : G →ₜ* B := ⟨ρ.toMonoidHom.codRestrict H t,ρ.continuous.subtype_mk _⟩
  have u : Atom (of_rep (incl H)) := restrict_atom f a
  have e := (atom_iff (A := B) (incl H)).mp u
  refine ⟨e.1,e.2 (ρ x).val fun y _ => ?_⟩
  exact congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp y.2).symm

theorem scalar_exponent (X : U n) {c : ℂ} (h : X.val = c • 1)
    {m : ℕ} (e : X.val.det ^ m = 1) : X ^ (n*m) = 1 := by
  rw [h,Matrix.det_smul,Fintype.card_fin,Matrix.det_one,mul_one] at e
  apply Subtype.ext
  change (X.val) ^ (n*m) = 1
  rw [h,smul_pow,one_pow,pow_mul,e,one_smul]

theorem kill_central_line (ρ : Rep G n) (a : Atom (of_rep ρ))
    (e : ∃ m : ℕ, m ≠ 0 ∧ ∀ y, (ρ y).val.det ^ m = 1)
    (f : Time →ₜ* G) (l : ∀ t y, y * f t = f t * y) (t : Time) : ρ (f t) = 1 := by
  obtain ⟨m,b,k⟩ := e
  let u := divide (n*m) t
  obtain ⟨d,c,r⟩ := atom_schur ρ a _ (l u)
  have z := scalar_exponent (ρ (f u)) r (k _)
  rw [← map_pow,← map_pow,show u ^ (n*m) = t from divided (Nat.mul_pos d (Nat.pos_of_ne_zero b)) t] at z
  exact z

end WeilDescent
end ReturnComparison.Gaussian
