import Gaussian.RationalCentering

/-! Torsion of the determinant is both observable and effective
for recognising the compact factor of an atom. -/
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

theorem char_power (ρ : Rep G n) (m : ℕ) :
    detCharacter ρ ^ m = 1 ↔ ∀ y, (ρ y).val.det ^ m = 1 := by
  constructor
  · intro e y
    exact congrFun (congrArg Subtype.val e) y
  · exact fun e => Subtype.ext (funext e)

theorem centering_transfer {e : Matching D D' baseQ}
    (l : Correspondence D' baseQ) (a : Parameters.Preserves e)
    (u : FiniteCharacters A)
    (ρ : Rep A n) (h : GeneralLinearForms.Unique.IrrOn Set.univ ρ)
    (τ : Rep (RationalGroup D') d) (b : e (of_rep (ρ.comp (basePart S))) = of_rep τ) :
    ∀ x, τ x = τ (baseSection T (basePart T x)) := by
  have c := inflate_atom (basePart S) (baseSection S) (base_retract S) ((atom_iff ρ).mpr h)
  have w : Atom (of_rep τ) := b ▸ transfer_atom e c
  refine centering T τ w ?_
  obtain ⟨m,x,k⟩ := det_torsion u ρ
  have z := (char_power (ρ.comp (basePart S)) m).mpr (fun y => k (basePart S y))
  refine ⟨m,x,(char_power τ m).mp ?_⟩
  rw [← det_match l a _ τ b,← map_pow,z,map_one]

theorem atom_table {e : Matching D D' baseQ}
    (l : Correspondence D' baseQ) (a : Parameters.Preserves e)
    (u : FiniteCharacters A) (ρ : Rep A n) (h : GeneralLinearForms.Unique.IrrOn Set.univ ρ) :
    table S (GeneralLinearForms.Unique.tr ρ) ∈ tables T := by
  obtain ⟨d,τ,b⟩ := exists_rep (e (of_rep (ρ.comp (basePart S))))
  have y := centering_transfer S T l a u ρ h τ b.symm
  refine ⟨_,⟨d,τ.comp (baseSection T),rfl⟩,?_⟩
  have w := a (of_rep (ρ.comp (basePart S)))
  rw [← b] at w
  refine Eq.trans ?_ w
  apply Germ.coe_eq.mpr
  refine Eventually.of_forall fun s => ?_
  exact congrArg (fun v : U d => v.val.trace) (y (s.value D')).symm

end WeilDescent
end ReturnComparison.Gaussian
