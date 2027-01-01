import Gaussian.ParameterTests

/-! Only three consequences of the source laws are needed at this
stage. No common group, group map, choices of local lifts, or comparison
of characters occurs in these input conditions. -/
noncomputable section
namespace ReturnComparison.Gaussian
open NumberField Filter Matrix RamanujanSelberg LocalLanglandsTheory
open GaussianFoundations.Motives.Arithmetic (exists_smul_prime liesOver)
open scoped Pointwise Topology ComplexConjugate
open Spectrum
namespace Parameters

variable {D D' : Datum} {K : Type} [Field K] [NumberField K] {ε : K →+* Qb}
  {v : Pl K} {p : Nat.Primes} {x : D.Z} {σ : GQ} {i : ℤ} {c : SU2}
  {n m : ℕ}

def Occurs (a : Pl K → Multiset ℂ) : Prop :=
  ∃ Y : RealIsobaricSum K, Y.Unitary ∧ ∀ᶠ v in cofinite, Y.HasIsobaricSatakeParameters v (a v)

def Spherical {n : ℕ} (D : Datum) (ε : K →+* Qb) (ρ : D.Z → Mat n)
    (a : Pl K → Multiset ℂ) : Prop :=
  ∀ᶠ v in cofinite, D.Unr ε ρ v (a v)

structure Correspondence (D : Datum) (ε : K →+* Qb) : Prop where
  parameters : ∀ a : Pl K → Multiset ℂ, Occurs a →
    ∃ n, ∃ ρ : D.Z → Mat n, D.IsRep ε ρ ∧ Spherical D ε ρ a
  forms : ∀ n (ρ : D.Z → Mat n), D.IsRep ε ρ →
    ∃ a, Occurs a ∧ Spherical D ε ρ a
  separation : ∀ n m (ρ : D.Z → Mat n) (τ : D.Z → Mat m), D.IsRep ε ρ → D.IsRep ε τ →
    ∀ a, Spherical D ε ρ a → Spherical D ε τ a →
      ∀ g, D.H ε g → (ρ g).trace = (τ g).trace

theorem of_laws (h : D.Laws ε) : Correspondence D ε := by
  classical
  constructor
  · rintro a ⟨Y,u,w⟩
    obtain ⟨ρ,t⟩ := h.par Y u (w.mono fun v k => ⟨a v,k⟩)
    exact ⟨_,ρ,t.2.1,w.mono fun v k => h.good _ ρ Y t v (a v) k⟩
  · intro n ρ r
    obtain ⟨Y,t⟩ := h.aut n ρ r
    let a (v : Pl K) : Multiset ℂ := if m : ∃ b, Y.HasIsobaricSatakeParameters v b
      then m.choose else 0
    have w : ∀ᶠ v in cofinite, Y.HasIsobaricSatakeParameters v (a v) := by
      filter_upwards [t.2.2] with v ⟨b,f,_⟩
      have l : ∃ b, Y.HasIsobaricSatakeParameters v b := ⟨_,f⟩
      dsimp only [a]
      rw [dite_eq_left l]
      exact l.choose_spec
    exact ⟨a,⟨Y,t.1,w⟩,w.mono fun v l => h.good _ _ _ t _ _ l⟩
  · intro n m ρ τ r s a u v
    exact h.unique n m ρ τ r s ((u.and v).mono fun w k => ⟨a w,k⟩)

theorem moment_eq {a b : Pl K → Multiset ℂ} (e : moments ε a = moments ε b) :
    ∀ᶠ v in cofinite, ∀ s : Test ε, s.v = v →
      ((a v).map (· ^ s.m)).sum = ((b v).map (· ^ s.m)).sum := by
  have k := values_eq (f := fun s : Test ε => ((a s.v).map (· ^ s.m)).sum)
    (g := fun s => ((b s.v).map (· ^ s.m)).sum) |>.mp e
  exact k.mono fun v l s r => by simpa only [r] using l s r

theorem spherical_iff (h : Correspondence D ε) {ρ : D.Z → Mat n} (r : D.IsRep ε ρ)
    {a : Pl K → Multiset ℂ} :
    Spherical D ε ρ a ↔ recording D ε (of_matrices r) = moments ε a := by
  refine ⟨reads_unr r,fun e => ?_⟩
  obtain ⟨b,_,u⟩ := h.forms _ _ r
  have t := moment_eq ((reads_unr r u).symm.trans e)
  filter_upwards [t,u] with v f g p x σ m c w
  exact (g p x σ m c w).trans (f (of_weil w c) rfl)

end Parameters

end ReturnComparison.Gaussian
