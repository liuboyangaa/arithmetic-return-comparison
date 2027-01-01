import Gaussian.ExactRow
import Gaussian.RowLayers
import GaussianModel.LanglandsGroup.PrimeLabels.Transfer

/-! Degree-one primes suffice to recover the joint range of all
compact observations, even those with nontrivial time variation.
The open field subgroup need not be normal. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Integers
open LanglandsGroupTheory Filter Topology Set
open GaussianFoundations.Ideles (Place)
open Maass.Legs (primesAbove eventually_primesAbove)

namespace Spectrum
variable {L : Lin} [World L] [Integers.Large L] {Θ : Theta L}
  {Z : Flow} {N : Cover Θ Z} {E : Type} [Field E] [NumberField E]
  (Λ : Labels N E) {A B : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [CompactSpace A] [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [CompactSpace B]
  {X : Type} [TopologicalSpace X] [T2Space X]

omit [Integers.Large L] in
theorem degree_one {Q : Λ.group → Prop}
    (h : ∀ᶠ v in cofinite, primeDegree v = 1 → ∀ u, Λ.IsFrob v u → Q u) :
    ∀ᶠ p in cofinite, ∀ u : Λ.group, IsFrobenius N p u → Q u := by
  filter_upwards [Λ.eventually_prime, eventually_primesAbove.mpr h] with p k l u w
  obtain ⟨v,m,sub,t,e,f⟩ := k _ w
  have a := Nat.dvd_one.mp ((sub 1).mp (by simp))
  have b : t = u := Subtype.ext (by simpa only [a,pow_one] using e)
  exact b ▸ l v m a t f

theorem degree_one_dense (ρ : Λ.group →ₜ* A) {C : Set A} (cl : IsClosed C)
    (h : ∀ᶠ v in cofinite, primeDegree v = 1 → ∀ u, Λ.IsFrob v u → ρ u ∈ C) :
    ∀ z, ρ z ∈ C := by
  intro z
  by_contra n
  obtain ⟨U,a,V,b,sub⟩ := mem_nhds_prod_iff.mp
    (continuous_mul.tendsto' (ρ z, 1) _ (mul_one _) (cl.isOpen_compl.mem_nhds n))
  let r : Λ.group := ⟨_,RayClassTheory.real_mem Λ.isOpen 1⟩
  obtain ⟨k,p,y,m,t⟩ := ((mapClusterPt_one_atTop_pow (ρ r)).frequently b).and_eventually
    (dense_in_subgroup Λ.isOpen (degree_one Λ h) (ρ.continuous.tendsto z a)) |>.exists
  exact sub (a := (ρ y,ρ r ^ k)) ⟨m,p⟩ (by simpa only [r,map_mul,map_pow] using t)

theorem degree_one_ext (ρ : Λ.group →ₜ* A) (σ : Λ.group →ₜ* B)
    {f : A → X} {g : B → X} (c : Continuous f) (d : Continuous g)
    (h : ∀ᶠ v in cofinite, primeDegree v = 1 → ∀ u, Λ.IsFrob v u → f (ρ u) = g (σ u)) :
    ∀ z, f (ρ z) = g (σ z) :=
  degree_one_dense Λ (ρ.prod σ) (isClosed_eq (c.comp continuous_fst) (d.comp continuous_snd)) h

end Spectrum

end ReturnComparison.Gaussian
