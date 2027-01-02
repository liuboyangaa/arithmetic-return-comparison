import Gaussian.IntegerEquivalence

noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Lin.Sub
open ShtukaTheory ShtukaTheory.ModelOverPrimes
open Filter Scalars
open scoped Classical
namespace ScalarActions
variable {L : Lin} [World L] {A B : Zones L} {f g : L.Map Unit Unit}
    {U V W : L.Div} {x y : Qbar} {a b : ℕ → Qbar}

open AbelianMotives.BaseExistence₄ GaussianFoundations.Large
open MeasureTheory GaussianFoundations.Places
open GaussianFoundations.Integers (placesOver)
open GaussianFoundations.Motives (ae_liesOver ordAt)
open scoped ENNReal
variable {σ : GalQ}

open AbelianMotives Independent
variable [Sheaves L] [Places L] {Z : Flow} {c : GaussianFoundations.Curve L Z}
    {γ : Z →ₜ* GalQ}

theorem tied_integer (M : Mx A) (h : Tied A c γ) (k : Tied B c γ) :
    Testable A B ↔ SameReadings A B 1 := by
  constructor
  · intro b
    obtain ⟨N,t⟩ := (fixed_iff M).mp b
    obtain ⟨σ,e⟩ := align t.overlap
    obtain rfl := aligned_identity e h k
    exact aligned_readings e
  exact fun e => (integer_iff M).mpr ⟨1,e⟩

theorem same_operation (M : Mx A) (h : Tied A c γ) (k : Tied B c γ) :
    Testable A B ↔ ∃ N : Mx B, N.op = M.op := by
  constructor
  · intro b
    have s := (tied_integer M h k).mp b
    refine ⟨transport M s,?_⟩
    funext a
    have l : pull 1 a = a := by funext D;ext i j;rfl
    exact congrArg M.op l
  rintro ⟨N,t⟩
  exact testable_of_overlap (M := M) (N := N)
    (overlap_of_agreement fun _ _ => by rw [t])

theorem exact_iff {C : Base} (d : ExactBase C) {Y : Zones C.L}
    (h : Tied Y C.R.curve C.E.galois) :
    Testable C.zones Y ↔ ArchAgreement C.zones Y ∧ Accurate C.E.galois C.R Y := by
  constructor
  · intro g
    obtain ⟨N,l⟩ := (fixed_iff C.mx).mp g
    have y := exact_transfer d l.overlap h
    exact ⟨(readings_split.mp y.1).1,y.2⟩
  rintro ⟨arch,k⟩
  apply (tied_integer C.mx C.tied h).mpr
  refine readings_split.mpr ⟨arch,fun p => ⟨(d p).1.trans (k p).1.symm,?_⟩⟩
  rw [law_eq (d p).1]
  filter_upwards [(zone_criterion C.tied.isMatch _ p (d p).1).mp (d p).2,
    (zone_criterion h.isMatch _ p (k p).1).mp (k p).2] with w i j
  exact realizes_unique i j

end ScalarActions
end ReturnComparison.Gaussian
