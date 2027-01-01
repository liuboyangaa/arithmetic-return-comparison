import Gaussian.CompactRisk

/-! Compactness is used on the absolute Galois group, never on a
class of possible extensions or matrix systems. -/
noncomputable section
namespace ReturnComparison.Gaussian
open AbelianMotives AbelianMotives.BaseExistence₄
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives
open GaussianFoundations.Integers (Cover Realisation placesOver)
open MeasureTheory Filter LanglandsGroupTheory Topology
open ShtukaTheory.ModelOverPrimes
open Grand (Arith thetaCode matrices)
open Maass RankTwoForms.Planes
open GaussianFoundations.Motives.GaloisCurveConstruction
open GaussianFoundations.Galois
open GaussianFoundations.Integers.Absolute
namespace Independent
variable {L Ω : Lin} [World L] [World Ω] {Z Y : Flow} {Θ : Integers.Theta L}
    {N : Cover Θ Z} {φ : Ext L Ω} {J : Cover (Θ.map φ.weak) Y}
    {γ : Z →ₜ* ShtukaTheory.GalQ}

open Set
variable [Sheaves Ω] [Places Ω] [Integers.Large L] [Sheaves L] [Places L]
    {R : Realisation N Ω} {P : Lin} [World P]
    {f : Ext Ω P} {K : Cover (Θ.map (f.comp R.ext).weak) Y} {q : Y →ₜ* Z}


open GaussianFoundations.Large (Same)
variable {A : Zones Ω}


open ShtukaTheory (AlgebraicPrime)
open scoped ENNReal
variable {p : Nat.Primes} {B : Set AlgebraicPrime} {C : Zones P}

theorem zero_simultaneous {X I : Type} [TopologicalSpace X] [CompactSpace X]
    {u : I → X → ℝ} (n : ∀ i x, 0 ≤ u i x) (k : ∀ i, Continuous (u i))
    (w : ∀ S : Finset I, ∀ ε : ℝ, 0 < ε → ∃ x : X, ∀ i ∈ S, u i x < ε) :
    ∃ x : X, ∀ i, u i x = 0 := by
  classical
  let J := Finset I × {ε : ℝ // 0 < ε}
  let E (j : J) := {x : X | ∀ i ∈ j.1, u i x ≤ j.2.val}
  have : Nonempty J := ⟨∅,1,one_pos⟩
  have c (j) : IsClosed (E j) := by
    simp only [E,ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le (k i) continuous_const
  have b (j) : (E j).Nonempty := by
    obtain ⟨x,h⟩ := w j.1 j.2 j.2.property
    exact ⟨x,fun i m => (h i m).le⟩
  have d : Directed (· ⊇ ·) E := by
    intro i j
    exact ⟨(i.1 ∪ j.1,⟨min i.2.val j.2.val,lt_min i.2.property j.2.property⟩),
      fun _ h t m => (h t (Finset.mem_union_left _ m)).trans (min_le_left ..),
      fun _ h t m => (h t (Finset.mem_union_right _ m)).trans (min_le_right ..)⟩
  obtain ⟨x,h⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    E d b (fun j => (c j).isCompact) c
  refine ⟨x,fun i => le_antisymm ?_ (n i x)⟩
  by_contra! p
  exact (half_lt_self p).not_ge
    (mem_iInter.mp h ({i},⟨_,half_pos p⟩) i (Finset.mem_singleton_self _))

theorem one_alignment (s : Spread Θ Θ.primes) (h : Tied A R.curve γ)
    (k : FiniteFit A) : ∃ a : GalQ, ∀ t : Test, risk R γ A t a = 0 := by
  apply zero_simultaneous (u := risk R γ A) (fun _ _ => ENNReal.toReal_nonneg)
  · exact fun t => continuous_iff_continuousAt.mpr fun a =>
      (continuousAt_const.congr_of_eventuallyEq 
        (show risk R γ A t =ᶠ[𝓝 a] fun _ => risk R γ A t a from risk_locally R γ A t a))
  intro S ε e
  obtain ⟨T,b,l⟩ := k S ε e
  obtain ⟨a,d⟩ := (T.control s h).2
  refine ⟨b*a,fun t m => ?_⟩
  rw [← loss_eq d (rational_tests s h k) b t]
  exact l t m

end Independent
end ReturnComparison.Gaussian
