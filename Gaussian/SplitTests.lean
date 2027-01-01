import Gaussian.ValuationRatios

/-! Separate a clopen from its complement by one logarithm on
the entire rational fibre, then do this for finitely many tests. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory ShtukaTheory.ModelOverPrimes Set Filter Topology
namespace Independent
open Scalars
variable {x y : Qbar} {u v : AlgebraicPrime}

def SplitsTest (x : Qbar) (t : Test) : Prop :=
  ∀ u v : AlgebraicPrime, u.p = t.p → v.p = t.p →
    u ∈ t.B → v ∉ t.B → logSize x u ≠ logSize x v

theorem separate_pair (e : u.p = v.p) (d : u ≠ v) :
    ∃ x : Qbarˣ, logSize x u ≠ logSize x v := by
  by_contra! all
  refine d (AlgebraicPrime.ext e (AbsoluteValue.ext fun x => ?_))
  by_cases n : x = 0
  · simp [n]
  exact Real.log_injOn_pos (u.abs.pos n) (v.abs.pos n) (all (Units.mk0 x n))

def crossPairs (u : AlgebraicPrime) (t : Test) :=
  {a : GalQ | a • u ∈ t.B} ×ˢ {b : GalQ | b • u ∉ t.B}

def discerned (u : AlgebraicPrime) (x : Qbarˣ) :=
  {s : GalQ × GalQ | logSize x (s.1 • u) ≠ logSize x (s.2 • u)}

theorem compact_pairs (u : AlgebraicPrime) (t : Test) : IsCompact (crossPairs u t) := by
  have q := t.loc.isLocallyConstant u
  have a : IsClosed {a : GalQ | a • u ∈ t.B} := by simpa using q.isClosed_fiber True
  have b : IsClosed {b : GalQ | b • u ∉ t.B} := by simpa using q.isClosed_fiber False
  exact a.isCompact.prod b.isCompact

theorem discerned_open (u : AlgebraicPrime) (x : Qbarˣ) : IsOpen (discerned u x) := by
  have g := ((log_simple x.ne_zero).loc.isLocallyConstant u).continuous
  exact isOpen_ne_fun (g.comp continuous_fst) (g.comp continuous_snd)

theorem discerned_cover (u : AlgebraicPrime) (t : Test) :
    crossPairs u t ⊆ ⋃ x, discerned u x := by
  rintro ⟨a,b⟩ ⟨i,j⟩
  obtain ⟨x,h⟩ := separate_pair (u := a • u) (v := b • u) rfl (fun m =>
    j (show b • u ∈ t.B from m ▸ (show a • u ∈ t.B from i)))
  exact mem_iUnion.mpr ⟨x,h⟩

theorem discerned_directed (u : AlgebraicPrime) : Directed (· ⊆ ·) (discerned u) := by
  intro x y
  obtain ⟨z,n,h⟩ := compress_valuations x.ne_zero y.ne_zero
  exact ⟨Units.mk0 z n,fun s l m => l (h _ _ m).1,fun s l m => l (h _ _ m).2⟩

theorem pair_on_orbit {t : Test} (e : u.p = t.p) (f : AlgebraicPrime → ℝ)
    (h : ∀ a b : GalQ, a • u ∈ t.B → b • u ∉ t.B → f (a • u) ≠ f (b • u)) :
    ∀ v w : AlgebraicPrime, v.p = t.p → w.p = t.p →
    v ∈ t.B → w ∉ t.B → f v ≠ f w := by
  intro v w i j
  obtain ⟨a,l⟩ := AlgebraicPrime.exists_smul_eq (e.trans i.symm)
  obtain ⟨b,r⟩ := AlgebraicPrime.exists_smul_eq (e.trans j.symm)
  rw [← l,← r]
  exact h a b

theorem cross_evaluation {α : Type} (P Q : α → Prop) (f : α → ℝ)
    (h : {a | P a} ×ˢ {b | Q b} ⊆ {s : α × α | f s.1 ≠ f s.2})
    (a b : α) (l : P a) (r : Q b) : f a ≠ f b :=
  h (show (a,b) ∈ {a | P a} ×ˢ {b | Q b} from ⟨l,r⟩)

theorem pair_ne {t : Test} {x : Qbarˣ} (h : crossPairs u t ⊆ discerned u x)
    (a b : GalQ) (l : a • u ∈ t.B) (r : b • u ∉ t.B) :
    logSize x (a • u) ≠ logSize x (b • u) :=
  cross_evaluation (fun g : GalQ => g • u ∈ t.B) (fun g => g • u ∉ t.B)
    (fun g => logSize x (g • u)) h a b l r

theorem split_from_pair {t : Test} (e : u.p = t.p) {x : Qbarˣ}
    (h : crossPairs u t ⊆ discerned u x) : SplitsTest x t :=
  pair_on_orbit e (logSize x) (pair_ne h)

theorem split_clopen_aux (t : Test) (u : AlgebraicPrime) (e : u.p = t.p) :
    ∃ x : Qbar, x ≠ 0 ∧ SplitsTest x t := by
  obtain ⟨x,h⟩ := (compact_pairs u t).elim_directed_cover (discerned u)
    (discerned_open u) (discerned_cover u t) (discerned_directed u)
  exact ⟨x,x.ne_zero,split_from_pair e h⟩

theorem split_clopen (t : Test) : ∃ x : Qbar, x ≠ 0 ∧ SplitsTest x t :=
  split_clopen_aux t _ (AlgebraicPrime.base_p (.inr t.p.property))

theorem split_tests (S : Finset Test) :
    ∃ x : Qbar, x ≠ 0 ∧ ∀ t ∈ S, SplitsTest x t := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simp⟩
  | @insert t S _ ih =>
    obtain ⟨x,n,f⟩ := split_clopen t
    obtain ⟨y,k,g⟩ := ih
    obtain ⟨z,m,h⟩ := compress_valuations n k
    refine ⟨z,m,fun r a u v i j l q d => ?_⟩
    rcases Finset.mem_insert.mp a with rfl | a
    · exact f u v i j l q (h _ _ d).1
    · exact g _ a u v i j l q (h _ _ d).2

end Independent
end ReturnComparison.Gaussian
