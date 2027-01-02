import Gaussian.DetectUniform

/-! Artin values for arbitrary lifts and the local unit test. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open LocalLanglandsTheory NumberField Function Filter
open WeilDeligneTheory
open CharactersWithLocalConditions (Fld Gal IsFrob exists_frob frob_pow)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate atPlace)
open GaussianFoundations.Ideles
open GaussianFoundations.Motives.Fields (layer)
open Parameters
open scoped Pointwise
variable {W : Candidate} {D D' : Datum} {k : Fld} [NumberField k]
    {φ : D.Z →ₜ* W.W} {φ' : D'.Z →ₜ* W.W}

variable {u : overField D ⊥ →* overWeil W ⊥}

theorem tied_lift (h : FiniteTied D u) (s : Test (incK k)) {x : D.Z}
    (e : D.prime s.p x = s.P) :
    W.artin (incK k) (tiedMap h (s.lift x e).val) = observed s := by
  obtain ⟨ι,b,t⟩ := h.fin s.p x
  have a := e
  let σ : WW ⊥ (D.prime s.p x) :=
    ⟨s.σ,by rw [a];exact bottom_test s⟩
  have r := t σ s.c (liftBottom D (s.lift x e).val) rfl
  have m := b (pointOf s) σ ⟨s.σ,test_in_W s⟩ bot_le a.symm rfl
  rw [← r] at m
  exact inv_eq_iff_eq_inv.mp m


variable {K : Type} [Field K] [NumberField K]
open RamanujanSelberg (Pl)

theorem unramified_read (χ : Class K →ₜ* Circle) :
    ∀ᶠ v : Pl K in cofinite, ∀ y z : (v.adicCompletion K)ˣ, ‖y.val‖ = ‖z.val‖ →
      χ (GeneralLinearForms.MainStatements₂.Weil2.atPlace v y) =
      χ (GeneralLinearForms.MainStatements₂.Weil2.atPlace v z) := by
  obtain ⟨N,n,r⟩ := GaussianFoundations.Ideles.exists_U_le_ker χ
  filter_upwards [SteinbergRankThree.eventually_atFin_mem_U K n] with v l y z a
  have b : ‖(y / z).val‖ = 1 := by
    rw [Units.val_div_eq_div_val, norm_div, a, div_self (norm_ne_zero_iff.mpr z.ne_zero)]
  have c := r _ (l _ b)
  change χ ((IdeleClassGroup.ofAdicCompletion (𝓞 K) K v) (y / z)) = 1 at c
  rw [map_div,map_div,div_eq_one] at c
  exact c

end WeilDescent
end ReturnComparison.Gaussian
