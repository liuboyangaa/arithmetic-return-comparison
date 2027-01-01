import Gaussian.ClosureProper

/-! The factors are those of the original Decomposes clause.
The arithmetic degree agrees with the period of the embedded point. -/
noncomputable section
namespace ReturnComparison.Gaussian
open QuaternionForms QuaternionForms.Translations
open GaussianFoundations GaussianFoundations.Laurent Function Topology Set
namespace ClosureComparison
variable {K L J G H : Type} [CField K] [CField L] [CField J]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  {α : Translations K Flow.line} {β : Translations L (Flow.line × G)}
  {δ : Translations J (Flow.line × H)} {i : K →ₒ L} {j : K →ₒ J}
  {f : L →ₒ J}
  {q : (Flow.line × H) ≃ₜ* (Flow.line × G)}
open QuaternionForms.Cone QuaternionForms.Spin
variable {D : Coordinates α}
namespace Coordinates
variable [α.Integral] (b : β.Extends α i (.fst _ G)) (R : D.Choices β i)
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {π : Representation ℂ G V}

omit [α.Integral] in
theorem time_degree (D : Coordinates α) (p : Nat.Primes) (s) :
    QuaternionForms.pos s = WeilGroup.deg (D.adic p s).1 * Real.log p := by
  have c := congrArg (Real.log ‖·‖) (D.adic_image p s)
  simp [WeilGroup.weilToQuaternion,norm_smul,
    Real.log_rpow (x := (p : ℝ)) (by exact_mod_cast p.property.pos)] at c
  linarith

theorem positive_degree (p : Nat.Primes) (w : WeilGroup p × S3) :
    Flow.line.pos (finite b R p w).1 = WeilGroup.deg w.1 * Real.log p := by
  change Flow.line.pos (mapAt b R p ((D.adic p).symm w)).1 = _
  rw [time_at,D.time_degree,(D.adic p).apply_symm_apply]

theorem degree_one (D : Coordinates α) (p : Nat.Primes) : ∃ x : WeilGroup p, WeilGroup.deg x = 1 := by
  obtain ⟨x,h⟩ := (Spot.cyclic ((D.top p).holds (eventually_image _ (D.above p))).1).exists_frobenius
  refine ⟨(D.adic p x).1,Int.cast_eq_one (α := ℝ) |>.mp ?_⟩
  exact (mul_eq_right₀ (log_prime_pos p).ne').mp ((D.time_degree p x).symm.trans h)

def Usual (π : Representation ℂ G V) (gamma : ℂ → ℂ) (F : Nat.Primes → ℂ → ℂ) : Prop :=
  FactorOf WeilReal.Basic (fun w => (π (infinite b R w).2).trace ℂ V) gamma ∧
    ∀ p : Nat.Primes, FactorOf (WeilGroup.Basic p) (fun w => (π (finite b R p w).2).trace ℂ V) (F p)

theorem factors_exist (un : IsUnitaryRep π) : ∃ gamma F, Usual b R π gamma F := by
  have act {W : Type} [Group W] [TopologicalSpace W] (r : W →ₜ* Flow.line × G) :
      IsUnitaryRep (π.comp ((MonoidHom.snd _ _).comp r.1)) :=
    ⟨fun _ => un.norm _,fun t => (un.continuous t).comp r.2.snd⟩
  obtain ⟨A,h⟩ := Factors.exists_real (act (infinite b R))
  choose F k using fun p : Nat.Primes =>
    Factors.exists_prime (act (finite b R p)) (D.degree_one p).choose_spec
  exact ⟨A,F,h,k⟩

end Coordinates
end ClosureComparison
end ReturnComparison.Gaussian
