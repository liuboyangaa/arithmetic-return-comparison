import Gaussian.PullOnFields

/-! Transfer of the *same* automorphic object, using only cofinite
rational data on the comparison map. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations Function Set Filter Topology
open LocalLanglandsTheory
open scoped Classical
namespace Parameters
open Twisted
variable {D D' : Datum} {K : Type} [Field K] [NumberField K] {η : K →+* Qb}
    {u : Spectrum.positive (fieldGroup D η)} {u' : Spectrum.positive (fieldGroup D' η)}
variable {e : D.Z ≃ₜ* D'.Z} {f g : D.Z → ℂ}
open Spectrum RamanujanSelberg
variable {n : ℕ} {ρ : D'.Z → Mat n} {Y : RealIsobaricSum K}

namespace RationalComparison
variable (C : RationalComparison D D' e)

include C in
theorem all_unr (h : Correspondence D η) (k : Correspondence D' η)
    (m : D'.IsRep η ρ) :
    ∀ᶠ v in cofinite, ∀ a, D.Unr η (ρ ∘ e) v a ↔ D'.Unr η ρ v a := by
  obtain ⟨b,_,w⟩ := k.forms _ _ m
  have q := rep C.lies m
  have r : Spherical D η (ρ ∘ e) b :=
    (spherical_iff h q).mpr ((C.on_fields h k m).trans (reads_unr m w))
  have t {A : Datum} {π : A.Z → Mat n} {v : Pl K} (l : A.Unr η π v (b v)) (a) :
      A.Unr η π v a ↔ ∀ s : Test η, s.v = v →
      ((b v).map (· ^ s.m)).sum = (a.map (· ^ s.m)).sum := by
    constructor
    · rintro j s rfl
      exact (l _ _ _ _ s.c (s.weil A)).symm.trans (j _ _ _ _ s.c (s.weil A))
    · intro u p x σ i c z
      exact (l p x σ i c z).trans (u (of_weil z c) rfl)
  filter_upwards [w,r] with v m' r' a
  exact (t r' a).trans (t m' a).symm

include C in
theorem same_attached (h : Correspondence D η) (k : Correspondence D' η) :
    D'.Attached η ρ Y ↔ D.Attached η (ρ ∘ e) Y := by
  constructor
  · rintro ⟨v,m,j⟩
    refine ⟨v,rep C.lies m,?_⟩
    filter_upwards [j,C.all_unr h k m] with w a t
    obtain ⟨b,l,r⟩ := a
    exact ⟨b,l,(t b).mpr r⟩
  · rintro ⟨v,m,j⟩
    have y := (rep_iff C.lies).mpr m
    refine ⟨v,y,?_⟩
    filter_upwards [j,C.all_unr h k y] with w a t
    obtain ⟨b,l,r⟩ := a
    exact ⟨b,l,(t b).mp r⟩

end RationalComparison
end Parameters
end ReturnComparison.Gaussian
