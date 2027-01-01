import Gaussian.FieldCoordinates

/-! Descent of continuous circle characters through a proper
surjection that maps a subgroup onto the desired open subgroup. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GeneralLinearForms.Unique (Cpt Der Hilbert pre IsOpenNormal componentMapKernel)
open GaussianFoundations
open GaussianFoundations.Motives (GalQ Qbar)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open LocalLanglandsTheory NumberField Function Topology Subgroup
open Parameters Realization OpenGroups
open scoped Classical
variable {W : Candidate} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
    {D : LocalLanglandsTheory.Datum} {A : Cpt}
    (S : Parameters.Clock D A) {φ : D.Z →ₜ* W.W}

variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem descend_circle (f : G →ₜ* H) (q : Surjective f) (p : IsClosedMap f)
    (χ : G →ₜ* Circle) (l : ∀ g, f g = 1 → χ g = 1) :
    ∃ ψ : H →ₜ* Circle, ∀ g, ψ (f g) = χ g := by
  choose s h using q
  have y (a b : G) (k : f a = f b) : χ a = χ b := by
    have r := l (a*b⁻¹) (by rw [map_mul,map_inv,k,mul_inv_cancel])
    rwa [map_mul,map_inv,mul_inv_eq_one] at r
  let ψ : H →* Circle := MonoidHom.mk' (fun x => χ (s x)) (fun x z =>
    (y (s (x*z)) (s x * s z) (by rw [h,map_mul,h,h])).trans (map_mul χ _ _))
  have m (g) : ψ (f g) = χ g := y _ _ (h _)
  have c : Continuous ψ := (p.isQuotientMap f.continuous (fun x => ⟨s x,h x⟩)).continuous_iff.mpr
    (χ.continuous.congr fun g => (m g).symm)
  exact ⟨⟨ψ,c⟩,m⟩

theorem pull_derived (f : G →ₜ* H) (p : IsClosedMap f)
    {U : Subgroup G} {V : Subgroup H} (e : U.map f.toMonoidHom = V)
    (l : ∀ g, f g = 1 → g ∈ (⁅U,U⁆ : Subgroup G).topologicalClosure)
    {x : G} (h : f x ∈ (⁅V,V⁆ : Subgroup H).topologicalClosure) :
    x ∈ (⁅U,U⁆ : Subgroup G).topologicalClosure := by
  subst V
  rw [← map_commutator] at h
  have u : ((⁅U,U⁆ : Subgroup G).map f.toMonoidHom).topologicalClosure ≤
      (⁅U,U⁆ : Subgroup G).topologicalClosure.map f.toMonoidHom :=
    topologicalClosure_minimal _ (map_mono (le_topologicalClosure _))
      (p _ (isClosed_topologicalClosure _))
  obtain ⟨y,r,t⟩ := u h
  have i : f y = f x := t
  exact (mul_mem_cancel_right (inv_mem r)).mp (l (x*y⁻¹) (by rw [map_mul,map_inv,i,mul_inv_cancel]))

end WeilDescent

end ReturnComparison.Gaussian
