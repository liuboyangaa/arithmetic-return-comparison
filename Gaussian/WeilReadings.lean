import Gaussian.WeilCharacters

/-! Relative to two independent local systems, the Artin characters
have identical Satake trace germs. -/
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

theorem same_recording (h : W.IsWeil) (l : Linked F θ) (k : Linked G ψ)
    (r : Correspondence G.datum i) (χ : Class K →ₜ* Circle) :
    recording F.datum i (valueChar h l i χ) = recording G.datum i (valueChar h k i χ) := by
  obtain ⟨_,ρ,b,e⟩ := matrix_form (valueChar h k i χ)
  obtain ⟨a,_,m⟩ := r.forms _ _ b
  rw [← e,reads_unr b m]
  apply values_eq.mpr
  filter_upwards [m] with v u s w
  subst v
  obtain ⟨σ,c,t,z⟩ := same_values h l k s
  let y : fieldGroup G.datum i := ⟨_,loc_in_field t c⟩
  have p : (valueChar h k i χ).val y = ((a s.v).map (· ^ s.m)).sum := by
    rw [← e]
    exact u _ _ _ _ _ t
  change (valueChar h l i χ).val (s.value F.datum) = _
  rw [← p,valueChar_apply,valueChar_apply]
  exact congrArg (fun a => (χ a : ℂ)) z.symm

end WeilDescent
end ReturnComparison.Gaussian
