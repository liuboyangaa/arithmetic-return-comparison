import Gaussian.FullDescent
import Gaussian.NormGalois

/-! A split pair of character maps for every open subgroup above
a finite field, including all twists of the splitting. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GeneralLinearForms.Unique (Cpt Der Hilbert pre IsOpenNormal HCh mv Types St_weil)
open GaussianFoundations GaussianFoundations.Ideles
open GaussianFoundations.Motives (GalQ)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open LocalLanglandsTheory NumberField Function Subgroup
open Parameters Realization OpenGroups
open scoped Classical
variable {W : Candidate} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
    {D : LocalLanglandsTheory.Datum} {A : Cpt}
    (S : Parameters.Clock D A) {φ : D.Z →ₜ* W.W} {V : Subgroup A}

structure Pairing (S : Parameters.Clock D A) (φ : D.Z →ₜ* W.W) (V : Subgroup A)
    (i : K →+* Qb) (T : (V →ₜ* Circle) →* HCh K) (R : HCh K →* (V →ₜ* Circle)) : Prop where
  lift (η : V →ₜ* Circle) (z : D.Z) (x : V) : (S.f z).2 = x.val →
    T η (W.artin i (φ z)) = η x
  back (χ : HCh K) (x : V) : R χ x = χ (W.artin i (φ (sec S x.val)))

theorem pairing (h : W.IsWeil) (t : ∀ z, W.gal (φ z) = D.gal z)
    (q : Surjective φ) (p : IsProperMap φ) (k : KilledBelow D φ)
    (o : IsOpen (V : Set A)) (j : ∀ z, φ z ∈ W.sub i ↔ (S.f z).2 ∈ V) :
    ∃ T R, Pairing S φ V i T R := by
  choose T l using rank_one_descent S h t q p k o j
  choose R r using section_char S h j
  have u (η ξ : V →ₜ* Circle) : T (η*ξ) = T η * T ξ := by
    ext1 c
    obtain ⟨z,rfl⟩ := class_onto (D := D) h q i c
    let x : V := ⟨_,(j z).mp z.2⟩
    change T (η*ξ) (W.artin i (φ z)) = T η (W.artin i (φ z)) * T ξ (W.artin i (φ z))
    rw [l _ z x rfl,l _ z x rfl,l _ z x rfl]
    rfl
  have v (χ ψ : HCh K) : R (χ*ψ) = R χ * R ψ := by
    ext1 x
    change R (χ*ψ) x = R χ x * R ψ x
    rw [r,r,r]
    rfl
  exact ⟨MonoidHom.mk' T u,MonoidHom.mk' R v,l,r⟩

end WeilDescent
end ReturnComparison.Gaussian
