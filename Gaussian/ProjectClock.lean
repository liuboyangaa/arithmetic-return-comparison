import Gaussian.ProjectTests

/-! A quotient of a compact factor. Time is left unchanged and
the Galois projection still has the original image. -/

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
open GaussianFoundations.Motives 
variable (S : Parameters.Clock D A) (N : Subgroup A) [N.Normal]
  (h : ∀ x ∈ N, S.γ x = 1)

def project (S : Parameters.Clock D A) (N : Subgroup A) [N.Normal] :
    D.Z →ₜ* Parameters.Time × (A ⧸ N) where
  toFun z := ((S.f z).1,QuotientGroup.mk (S.f z).2)
  map_one' := by simp
  map_mul' x y := by simp
  continuous_toFun := S.f.continuous.fst.prodMk (QuotientGroup.continuous_mk.comp S.f.continuous.snd)

omit [IsTopologicalGroup A] in
theorem surj : Surjective (project S N) := by
  rintro ⟨u,y⟩
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
  refine ⟨S.f.symm (u,x),?_⟩
  change ((S.f _).1,QuotientGroup.mk (S.f _).2) = _
  rw [S.f.apply_symm_apply]

def lower {Y : Type} [Group Y] [TopologicalSpace Y]
    (f : A →ₜ* Y) (k : ∀ x ∈ N, f x = 1) : A ⧸ N →ₜ* Y where
  toMonoidHom := QuotientGroup.lift N f.toMonoidHom (fun x hx => k x hx)
  continuous_toFun := QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr f.continuous

def reduce : Map D (Parameters.Time × (A ⧸ N)) where
  q := project S N
  onto := surj S N
  γ := ⟨(lower N S.γ h).toMonoidHom.comp (MonoidHom.snd _ _),
    (lower N S.γ h).continuous.comp continuous_snd⟩
  lies := S.gal

def clock : Parameters.Clock (reduce S N h).datum (A ⧸ N) where
  f := ContinuousMulEquiv.refl _
  modulus p σ n c d := by
    have t := S.modulus p σ n c d
    rw [map_mul] at t
    exact t
  γ := lower N S.γ h
  gal _ := rfl

theorem time (x) : ((clock S N h).f ((reduce S N h).π x)).1 = (S.f x).1 := rfl

theorem second (x) :
    ((clock S N h).f ((reduce S N h).π x)).2 = QuotientGroup.mk (S.f x).2 := rfl

end Reduction
end ReturnComparison.Gaussian
