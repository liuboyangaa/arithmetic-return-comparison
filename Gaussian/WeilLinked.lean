import Gaussian.WeilReadings

/-! For locally linked quotient maps, agreement on all idèle classes
is a conclusion of the rational comparison, not an assumption. -/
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

variable {e : Z ≃ₜ* Y}

theorem artin_agree (h : W.IsWeil) (l : Linked F θ) (k : Linked G ψ)
    (C : RationalComparison F.datum G.datum e)
    (r : Correspondence F.datum i) (s : Correspondence G.datum i) :
    Agrees θ.toMonoidHom (ψ.toMonoidHom.comp e.toMonoidHom) i := by
  intro z m
  let x : fieldGroup F.datum i := ⟨z,(lies l i z).mp m⟩
  apply class_ext
  intro χ
  exact (all_fields C.lies C.opens C.base C.reads r s (same_recording h l k s χ) x).symm

theorem inner_of_linked (h : W.IsWeil) (l : Linked F θ) (k : Linked G ψ)
    (C : RationalComparison F.datum G.datum e)
    (a : ∃ᶠ n in atTop, Correspondence F.datum (towerAt n) ∧
      Correspondence G.datum (towerAt n)) :
    Inner θ.toMonoidHom (ψ.toMonoidHom.comp e.toMonoidHom) := by
  apply rigidity h
  · intro z
    change W.gal (θ z) = W.gal (ψ (e z))
    rw [l.gal,k.gal]
    exact (C.lies z).symm
  · exact a.mono fun _ b => artin_agree h l k C b.1 b.2

end WeilDescent
end ReturnComparison.Gaussian
