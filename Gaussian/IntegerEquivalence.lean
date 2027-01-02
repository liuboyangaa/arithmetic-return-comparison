import Gaussian.DescendingReadings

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

theorem testable_of_overlap {M : Mx A} {N : Mx B} (h : Overlap M N) : Testable A B := by
  intro w c
  obtain ⟨P,_,e,k⟩ := h w c
  exact ⟨P,_,e,_,_,k⟩

theorem integer_rational (t : ℕ → ℤ) : rationalEntries (integerDiag t) := by
  intro D i j
  by_cases b : i = j
  · exact ⟨t D,by simp [integerDiag,diag,b]⟩
  exact ⟨0,by simp [integerDiag,diag,b]⟩

def FixedRational (M : Mx A) (N : Mx B) : Prop :=
  M.ultra = N.ultra ∧ M.sites = N.sites ∧
    ∀ a : Big, rationalEntries a → N.op a = M.op a

theorem FixedRational.overlap {M : Mx A} {N : Mx B} (h : FixedRational M N) :
    Overlap M N := overlap_of_agreement (fun t _ => h.2.2 _ (integer_rational t))

variable [Sheaves L] [Places L]

theorem extend_rational (M : Mx A) (h : SameReadings A B σ) :
    ∃ N : Mx B, FixedRational M N :=
  ⟨transport M h,rfl,rfl,fun _ k => transport_fixes M h k⟩

theorem integer_iff (M : Mx A) :
    Testable A B ↔ ∃ σ, SameReadings A B σ := by
  constructor
  · intro h
    obtain ⟨σ,d⟩ := global_cost h
    exact ⟨σ,d.readings⟩
  rintro ⟨σ,k⟩
  obtain ⟨N,h⟩ := extend_rational M k
  exact testable_of_overlap h.overlap

theorem fixed_iff (M : Mx A) :
    Testable A B ↔ ∃ N : Mx B, FixedRational M N := by
  constructor
  · intro h
    obtain ⟨_,k⟩ := (integer_iff M).mp h
    exact extend_rational M k
  rintro ⟨N,h⟩
  exact testable_of_overlap h.overlap

end ScalarActions
end ReturnComparison.Gaussian
