import Gaussian.Descent
import Gaussian.Domination
import Gaussian.Profinite
import Gaussian.Datum
import GaussianModel.FiniteCovers.Algebraicity.Main
import GaussianModel.FiniteCovers.Assembly.ArtinRepresentations

/-! The component condition is now a conclusion. The absolute stage is
constructed above the given cover and the connected subgroup descends. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory LanglandsGroupTheory Function
open GaussianFoundations GaussianFoundations.Integers
open GaussianFoundations.Motives (HasReadings TrueFrobenius)
open FiniteCoverTheory

variable {L : Lin} [World L] [Integers.Large L] [HasReadings L]
  {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {γ : Z →ₜ* GalQ}

theorem cover_components (k : CoversGal N γ) (z : Z) :
    γ z = 1 ↔ z ∈ connectedComponent (1 : Z) := by
  constructor
  · intro e
    obtain ⟨A, _, _, _, Y, q, T, F, E, sat, spread, ground, ab, eq⟩ := absolute_above k
    let S : Stage A Y := ⟨T, F, ground, E, ab, spread, sat⟩
    obtain ⟨y, rfl⟩ := q.surjective z
    have g : S.T.galois y = 1 := by
      change E.galois y = 1
      rw [eq]
      exact e
    have h := (FiniteCoverTheory.Join.galois_eq_one_iff S.existence y).mp g
    simpa using q.hom.continuous.mapsTo_connectedComponent 1 h
  · intro h
    simpa using γ.continuous.mapsTo_connectedComponent 1 h

theorem maximal_true [Sheaves L] [Places L] {M : Cover Θ (.prod GalQ)}
    (t : TrueFrobenius M) (N : Cover Θ Z) :
    N.field ≤ M.field ↔ TotallyDisconnectedSpace Z.ker :=
  maximal_of_components t (fun h => cover_components h) N

theorem base_components (B : AbelianMotives.Base) (z : B.Z) :
    B.E.galois z = 1 ↔ z ∈ connectedComponent (1 : B.Z) := by
  have := B.ground.large
  have := B.ground.readings
  exact cover_components ((cover_iff B.R).mpr B.tied.isMatch) z

theorem base_descent (B : AbelianMotives.Base) (H : Subgroup GalQ)
    (T : Type) [Group T] [TopologicalSpace T] [TotallyDisconnectedSpace T] :
    ∃ e : (H →ₜ* T) ≃ₜ (overGroup B.E.galois H →ₜ* T),
      ∀ f x, e f x = f (overMap B.E.galois H x) :=
  ⟨restrictedDescent (matches_onto B.tied.isMatch) (base_components B) H,fun _ _ => rfl⟩

/-- For the candidate under study use only open point stabilizers on
the algebraic numbers and the one-sided tests on one Frobenius per prime. -/
theorem candidate_components [Sheaves L] [Places L] {M : Cover Θ (.prod GalQ)}
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (t : TrueFrobenius M) (f : G ≃ₜ* Z) (π : G →* GalQ)
    (op : ∀ a : Qbar, IsOpen {g | π g a = a}) (h : OneWay N (datumProjection f π op)) :
    Surjective π ∧ ∀ x, π x = 1 ↔ x ∈ connectedComponent (1 : G) := by
  have k := (one_iff_of_true t).mp h
  refine ⟨fun a => ?_, fun x => ?_⟩
  · obtain ⟨z,e⟩ := cover_onto k a
    exact ⟨f.symm z,e⟩
  · have e := cover_components k (f x)
    change π (f.symm (f x)) = 1 ↔ _ at e
    rw [f.symm_apply_apply] at e
    rw [e]
    exact ⟨fun m => by simpa using (map_continuous f.symm).mapsTo_connectedComponent 1 m,
      fun m => by simpa using (map_continuous f).mapsTo_connectedComponent 1 m⟩

end ReturnComparison.Gaussian
