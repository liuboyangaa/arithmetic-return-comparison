import Gaussian.TraceReadings
import GaussianModel.Foundations.Motives.Arithmetic.RegularRepresentation
import GaussianModel.Foundations.Motives.ArtinInduction.GeometricProgressions

/-! For spectra represented in the same field, the trace germ on
degree-one primes already recovers the whole cofinite spectral germ.
The original covers and labels may differ. -/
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

variable {n m : ℕ} {ρ : Λ.group →ₜ* U n} {σ : Λ.group →ₜ* U m}
  {a b : Place E → ℂ}

variable {Λ}

theorem Reads.roots (h : Reads ρ a) (k : Reads σ a) (z : Λ.group) :
    (ρ z).val.charpoly.roots = (σ z).val.charpoly.roots := by
  apply Motives.Arithmetic.eq_of_power_sums
  intro j
  rw [← Motives.Induction.trace_pow,← Motives.Induction.trace_pow]
  have e := h.unique k (z ^ j)
  change (((Submonoid.subtype _).comp ρ.toMonoidHom) (z ^ j)).trace =
    (((Submonoid.subtype _).comp σ.toMonoidHom) (z ^ j)).trace at e
  rw [map_pow,map_pow] at e
  exact e

omit [Integers.Large L] in
theorem Reads.congr (h : Reads ρ a) (e : ∀ᶠ v in cofinite, primeDegree v = 1 → a v = b v) :
    Reads ρ b := by
  filter_upwards [h,e] with v m t d
  obtain ⟨u,w,l⟩ := m d
  exact ⟨u,w,l.trans (t d)⟩

variable {α β : Place E → Multiset ℂ}

theorem spectrum_iff (h : Λ.Represents α) (k : Λ.Represents β) :
    (∀ᶠ v in cofinite, primeDegree v = 1 → (α v).sum = (β v).sum) ↔
      α =ᶠ[cofinite] β := by
  constructor
  · intro e
    obtain ⟨_,ρ,l⟩ := h
    obtain ⟨_,σ,t⟩ := k
    have w := ((reads_of_spectrum l).congr e).roots (reads_of_spectrum t)
    filter_upwards [Λ.eventually_exists,l,t] with v ⟨u,m⟩ f g
    exact (f u m).symm.trans ((w u).trans (g u m))
  · exact fun e => e.mono fun _ k _ => congrArg Multiset.sum k

theorem represented_iff (h : Represents Θ α) (k : Represents Θ β) :
    (∀ᶠ v in cofinite, primeDegree v = 1 → (α v).sum = (β v).sum) ↔
      α =ᶠ[cofinite] β := by
  obtain ⟨_,⟨⟨Λ⟩,f⟩,_,g⟩ := (h.eventually.and k.eventually).exists
  exact spectrum_iff (f Λ) (g Λ)

end Spectrum

end ReturnComparison.Gaussian
