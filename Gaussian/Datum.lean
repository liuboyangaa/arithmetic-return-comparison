import Gaussian.Cover
import Gaussian.Base

/-! Apply projection rigidity to the relevant fields of a Langlands
datum, keeping the ambient group and its identification arbitrary.
No continuity of the Galois map is assumed. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory Filter Topology NumberField MulAction LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Integers
open GaussianFoundations.Motives.Conductors (Matches)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Z : Flow} {L : Lin} [World L] {Θ : Integers.Theta L} {N : Cover Θ Z}
  {γ : Z →ₜ* GalQ} {π : G →* GalQ}

theorem datum_continuous (op : ∀ a : Qbar, IsOpen {g | π g a = a}) : Continuous π := by
  apply continuous_of_continuousAt_one π
  rw [ContinuousAt, map_one]
  intro U h
  obtain ⟨K, _, _, sub⟩ := Motives.GalQ.exists_field h
  obtain ⟨a, _, e⟩ := generator_fix K
  rw [← e] at sub
  refine mem_map.mpr (mem_of_superset
    ((op a).mem_nhds (x := 1) (by simp)) (fun g k => sub ?_))
  rw [SetLike.mem_coe, mem_stabilizer_iff, RingOfIntegers.ext_iff]
  exact k

def datumProjection (f : G ≃ₜ* Z) (π : G →* GalQ)
    (op : ∀ a : Qbar, IsOpen {g | π g a = a}) : Z →ₜ* GalQ :=
  ⟨π.comp f.symm.toMonoidHom, (datum_continuous op).comp f.symm.continuous⟩

/-- These premises have precisely the shape of Datum.isOpen, Same.gal
and Same.ker, with f in the direction used by the original statement. -/
theorem datum_comparison [Integers.Large L] (h : CoversGal N γ)
    (f : G ≃ₜ* Z) (op : ∀ a : Qbar, IsOpen {g | π g a = a})
    (gal : ∀ U ∈ 𝓝 (1 : GalQ), ∀ᶠ p : Nat.Primes in cofinite,
      ∀ z, IsFrobenius N p (f z) → ∃ σ, Motives.IsFrobenius p σ ∧ σ⁻¹ * π z ∈ U)
    (ker : ∀ z, π z = 1 ↔ z ∈ connectedComponent (1 : G)) :
    (∃! a : GalQ, ∀ z, π z * a = a * γ (f z)) ∧
      ∀ u, γ u = 1 ↔ u ∈ connectedComponent (1 : Z) := by
  have test : CoversGal N (datumProjection f π op) := by
    intro U o
    filter_upwards [gal U o] with p k z hz
    exact k (f.symm z) (by simpa)
  obtain ⟨a, e, only⟩ := (cover_projection_iff h).mp test
  change ∀ z, π (f.symm z) * a = a * γ z at e
  refine ⟨⟨a, fun z => by simpa using e (f z), fun b k => only b fun z => ?_⟩, fun u => ?_⟩
  · change π (f.symm z) * b = b * γ z
    simpa using k (f.symm z)
  have k : γ u = 1 ↔ π (f.symm u) = 1 := by
    rw [← mul_right_inj a, ← e, mul_one, mul_eq_right]
  rw [k, ker]
  exact ⟨fun x => by simpa using (map_continuous f).mapsTo_connectedComponent 1 x,
    fun x => by simpa using (map_continuous f.symm).mapsTo_connectedComponent 1 x⟩

/-- This implication only requires the stated data on the very same
cover as B. It does not assume that B's cover is absolute. -/
theorem datum_on_base (B : AbelianMotives.Base)
    (f : G ≃ₜ* B.Z) (op : ∀ a : Qbar, IsOpen {g | π g a = a})
    (gal : ∀ U ∈ 𝓝 (1 : GalQ), ∀ᶠ p : Nat.Primes in cofinite,
      ∀ z, IsFrobenius B.E.toCover p (f z) → ∃ σ, Motives.IsFrobenius p σ ∧ σ⁻¹ * π z ∈ U)
    (ker : ∀ z, π z = 1 ↔ z ∈ connectedComponent (1 : G)) :
    (∃! a : GalQ, ∀ z, π z * a = a * B.E.galois (f z)) ∧
      ∀ u, B.E.galois u = 1 ↔ u ∈ connectedComponent (1 : B.Z) := by
  have := B.ground.large
  exact datum_comparison ((cover_iff B.R).mpr B.tied.isMatch) f op gal ker

end ReturnComparison.Gaussian
