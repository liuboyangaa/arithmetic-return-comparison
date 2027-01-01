import Gaussian.SeparateInputs

/-! A comparison without groups identifies all characters of
the time line. The formula holds at every number-field test. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GeneralLinearForms.Unique GaussianFoundations NumberField Function LocalLanglandsTheory Filter
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open Parameters Spectrum
open ModelCorollaries.Statement (Rep)
open scoped Classical
variable {W : Candidate} {D D' : LocalLanglandsTheory.Datum} {A B : Cpt}
  (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
  {φ : D.Z →ₜ* W.W} {n d : ℕ}
  {G : Type} [Group G] [TopologicalSpace G]

def baseTime : RationalGroup D →ₜ* Time :=
  (ContinuousMonoidHom.fst _ _).comp ((S.f : D.Z →ₜ* Time × A).comp (incl _))

theorem raw_time {K : Type} [Field K] [NumberField K] {i : K →+* Qb} (s : Test i) :
    (S.f (s.value D).val).1.toAdd =
      ((s.v.asIdeal.inertiaDeg ℤ : ℤ) * (-s.m : ℤ) : ℤ) * Real.log s.p := by
  let σ := D.gal (s.choice D) * s.σ * (D.gal (s.choice D))⁻¹
  have q : (s.value D).val = (s.choice D)⁻¹ * (D.w s.p σ * D.s s.p s.c) * s.choice D := rfl
  rw [q,map_mul,map_mul,map_inv]
  simp only [Prod.fst_mul,Prod.fst_inv,mul_comm _ (S.f (s.choice D)).1,← mul_assoc,
    mul_inv_cancel,one_mul]
  exact S.modulus _ _ _ s.c (change_degree (s.weil D))

theorem same_time (s : Test baseQ) : baseTime S (s.value D) = baseTime T (s.value D') :=
  Multiplicative.toAdd.injective ((raw_time S s).trans (raw_time T s).symm)

def circlePositive (η : G →ₜ* Circle) : positive G :=
  ⟨fun x => (η x : ℂ),1,Automorphic.isChar_one_iff.mpr
    ⟨continuous_subtype_val.comp η.continuous,fun _ => Circle.norm_coe _,
      fun x y => by rw [map_mul,Circle.coe_mul]⟩⟩

theorem transfer_time {e : Matching D D' baseQ} (l : Correspondence D' baseQ)
    (a : Parameters.Preserves e) (ξ : Time →ₜ* Circle) :
    e (circlePositive (ξ.comp (baseTime S))) = circlePositive (ξ.comp (baseTime T)) := by
  apply recording_injective l
  rw [a _,recordings_eq]
  exact Eventually.of_forall fun p s _ => congrArg (fun t => (ξ t : ℂ)) (same_time S T s)

end WeilDescent
end ReturnComparison.Gaussian
