import Gaussian.ProjectData

noncomputable section
namespace ReturnComparison.Gaussian
namespace Reduction
open GeneralLinearForms.Unique GaussianFoundations Function Set Filter Topology
open LocalLanglandsTheory Parameters Spectrum
open GaussianFoundations.Motives (GalQ)
open WeilDescent WeilDescent.Native
open scoped Classical
variable {D D' : LocalLanglandsTheory.Datum} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
  {A B : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
open RamanujanSelberg (Pl)
namespace Map
variable (f : Map D B)
  {v : Pl K} {p : Nat.Primes} {σ : GQ} {m : ℤ} {n : ℕ}

omit [NumberField K] in
theorem subgroup (i : K →+* Qb) (x : D.Z) :
    f.datum.H i (f.π x) ↔ D.H i x := by
  unfold Datum.H
  rw [gal]

theorem weil (x : D.Z) :
    f.datum.Weil i v p (f.π x) σ m ↔ D.Weil i v p x σ m := by
  unfold Datum.Weil
  rw [f.below]

variable {ρ : f.datum.Z → LocalLanglandsTheory.Mat n}

omit [NumberField K] in
theorem pull (h : f.datum.IsRep i ρ) : D.IsRep i (ρ ∘ f.π) := by
  refine ⟨?_,?_,?_,h.cont.comp f.π.continuous.continuousOn (fun x l => (f.subgroup i x).mpr l)⟩
  · rw [comp_apply,map_one,h.one]
  · intro x y u v
    simp only [comp_apply,map_mul]
    exact h.mul _ _ ((f.subgroup i x).mpr u) ((f.subgroup i y).mpr v)
  · exact fun x u => h.unitary _ ((f.subgroup i x).mpr u)

theorem spherical {a : Pl K → Multiset ℂ} :
    Spherical f.datum i ρ a ↔ Spherical D i (ρ ∘ f.π) a := by
  constructor
  · intro h
    filter_upwards [h] with v t p x σ m c l
    rw [comp_apply,← local_map]
    exact t _ _ _ _ _ ((f.weil x).mpr l)
  · intro h
    filter_upwards [h] with v t p x σ m c l
    obtain ⟨x,rfl⟩ := f.surj x
    rw [local_map]
    exact t _ _ _ _ _ ((f.weil x).mp l)

theorem complete (h : CompleteTests D) : CompleteTests f.datum := by
  refine ⟨?_,fun n ρ r => ?_⟩
  · intro u v e
    obtain ⟨d,ρ,p,rfl⟩ := matrix_form u
    obtain ⟨n,τ,q,rfl⟩ := matrix_form v
    obtain ⟨a,k⟩ := h.2 _ _ (f.pull p)
    obtain ⟨b,l⟩ := h.2 _ _ (f.pull q)
    have w := h.1 ((reads_unr (f.pull p) k).trans
      (((reads_unr p (f.spherical.mpr k)).symm.trans
        (e.trans (reads_unr q (f.spherical.mpr l)))).trans (reads_unr (f.pull q) l).symm))
    apply Subtype.ext
    funext z
    obtain ⟨x,a⟩ := f.surj z
    have j : D.H baseQ x := base_mem D x
    have y := congrFun (congrArg Subtype.val w) ⟨x,j⟩
    change (ρ (f.π x)).trace = (τ (f.π x)).trace at y
    rw [a] at y
    exact y
  · obtain ⟨a,m⟩ := h.2 _ _ (f.pull r)
    exact ⟨a,f.spherical.mpr m⟩

end Map
end Reduction
end ReturnComparison.Gaussian
