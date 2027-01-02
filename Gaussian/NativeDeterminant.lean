import Gaussian.NativeMatching

/-! Descent to the compact factor uses test injectivity only. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent.Native
open GeneralLinearForms.Unique GaussianFoundations NumberField Function LocalLanglandsTheory Filter
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open Parameters Spectrum
open ModelCorollaries.Statement (Rep)
open scoped Classical
variable {W : Candidate} {D D' : LocalLanglandsTheory.Datum} {A B : Cpt}
  (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
  {φ : D.Z →ₜ* W.W} {n d : ℕ}
  {G : Type} [Group G] [TopologicalSpace G]


theorem complete_det {e : Matching D D' baseQ} (l : CompleteTests D')
    (a : Parameters.Preserves e) (ρ : Rep (fieldGroup D baseQ) n) (τ : Rep (fieldGroup D' baseQ) d)
    (b : e (of_rep ρ) = of_rep τ) :
    e (detCharacter ρ) = detCharacter τ := by
  apply l.1
  rw [a _,recordings_eq]
  have u := (a (of_rep ρ)).symm
  rw [b] at u
  filter_upwards [weights_match u] with p k s v
  rw [det_weights,det_weights,k s v]


theorem complete_center {e : Matching D D' baseQ}
    (l : CompleteTests D') (a : Parameters.Preserves e)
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
  rw [← complete_det l a _ τ b,← map_pow,z,map_one]

theorem complete_atom {e : Matching D D' baseQ}
    (l : CompleteTests D') (a : Parameters.Preserves e)
    (u : FiniteCharacters A) (ρ : Rep A n) (h : GeneralLinearForms.Unique.IrrOn Set.univ ρ) :
    table S (GeneralLinearForms.Unique.tr ρ) ∈ tables T := by
  obtain ⟨d,τ,b⟩ := exists_rep (e (of_rep (ρ.comp (basePart S))))
  have y := complete_center S T l a u ρ h τ b.symm
  refine ⟨_,⟨d,τ.comp (baseSection T),rfl⟩,?_⟩
  have w := a (of_rep (ρ.comp (basePart S)))
  rw [← b] at w
  refine Eq.trans ?_ w
  apply Germ.coe_eq.mpr
  refine Eventually.of_forall fun s => ?_
  exact congrArg (fun v : U d => v.val.trace) (y (s.value D')).symm


end WeilDescent.Native
end ReturnComparison.Gaussian
