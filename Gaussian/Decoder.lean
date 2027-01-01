import Gaussian.Main

/-! A measurable decoder from positive-degree Galois elements. It needs
neither a zone enumeration nor any measurable choice of Frobenius lifts. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory ShtukaTheory.ModelOverPrimes MeasureTheory Set
open scoped Classical

variable {p : Nat.Primes} {v w : AlgebraicPrime} {g : GalQ} {j : ℕ}

def Marks (p : Nat.Primes) (j : ℕ) (g : GalQ) (v : AlgebraicPrime) : Prop :=
  v.p = p ∧ ∃ hp : v.p.Prime, g ∈ slice (localGroup v hp) j

theorem marks_conj (m : Marks p j g v) (a : GalQ) :
    Marks p j (a * g * a⁻¹) (a • v) := by
  obtain ⟨e,h,b⟩ := m
  exact ⟨e,h,local_of_residue (v := a • v) h fun _ hx => conjugate_power h b a hx⟩

theorem marks_unique (n : 0 < j) (m : Marks p j g v) (l : Marks p j g w) : v = w := by
  obtain ⟨_,h,k⟩ := m
  obtain ⟨_,u,b⟩ := l
  exact fixed_unique (positive_ne_one h n k) (local_fixed h k) (local_fixed u b)

theorem compact_test (p : Nat.Primes) (j : ℕ) {P : AlgebraicPrime → Prop}
    (test : AlgebraicPrime.LocConst P) : IsCompact {g : GalQ | ∃ v, Marks p j g v ∧ P v} := by
  let v := AlgebraicPrime.base p
  have e : v.p = p := AlgebraicPrime.base_p (.inr p.property)
  have hp : v.p.Prime := by rw [e]; exact p.property
  let f (x : GalQ × GalQ) := x.1 * x.2 * x.1⁻¹
  have q : IsClosed {a : GalQ | P (a • v)} :=
    by simpa using (test.isLocallyConstant v).isClosed_fiber True
  convert (q.isCompact.prod (all_residues_compact hp j)).image
    (show Continuous f by unfold f; fun_prop) using 1
  ext u
  constructor
  · rintro ⟨w,hw,pw⟩
    obtain ⟨a,rfl⟩ := AlgebraicPrime.exists_smul_eq (e.trans hw.1.symm)
    have h : Marks p j (a⁻¹ * u * (a⁻¹)⁻¹) v := by simpa using marks_conj hw a⁻¹
    obtain ⟨_,_,k⟩ := h
    exact ⟨(a, _), ⟨pw, k⟩, by simp [f, ← mul_assoc]⟩
  · rintro ⟨⟨a,b⟩,⟨k,m⟩,rfl⟩
    exact ⟨a • v, marks_conj ⟨e,hp,m⟩ a, k⟩

def decode (p : Nat.Primes) (j : ℕ) (g : GalQ) : AlgebraicPrime :=
  if h : ∃ v, Marks p j g v then h.choose else AlgebraicPrime.base p

theorem decode_eq (n : 0 < j) (m : Marks p j g v) : decode p j g = v := by
  rw [decode, dite_eq_left (show ∃ w, Marks p j g w from ⟨v,m⟩)]
  exact marks_unique n (Exists.choose_spec _) m

theorem decode_prime (p : Nat.Primes) (j : ℕ) (g : GalQ) : (decode p j g).p = p := by
  unfold decode
  split_ifs with h
  · exact h.choose_spec.1
  · exact AlgebraicPrime.base_p (.inr p.property)

theorem decode_measurable (p : Nat.Primes) (n : 0 < j) : Measurable (decode p j) := by
  refine Measurable.mono ?_ le_rfl measurableSpace_eq.le
  apply measurable_generateFrom
  intro s test
  have eq : decode p j ⁻¹' s = {g | ∃ v, Marks p j g v ∧ v ∈ s} ∪
      ({g | ∃ v, Marks p j g v ∧ True}ᶜ ∩ {g | AlgebraicPrime.base p ∈ s}) := by
    ext g
    by_cases h : ∃ v, Marks p j g v
    · obtain ⟨v,hv⟩ := h
      refine ⟨fun m => Or.inl ⟨v,hv,by rwa [← decode_eq n hv]⟩,?_⟩
      rintro (⟨w,hw,b⟩ | ⟨bad,_⟩)
      · rwa [mem_preimage, decode_eq n hw]
      · exact (bad ⟨v,hv,trivial⟩).elim
    · simp [decode,show ∀ v, ¬ Marks p j g v from not_exists.mp h]
  rw [eq]
  exact (compact_test p j test).measurableSet.union
    ((compact_test p j (AlgebraicPrime.locConst_const True)).measurableSet.compl.inter
      (measurable_const (a := AlgebraicPrime.base p) (AlgebraicPrime.LocConst.measurableSet test)))

end ReturnComparison.Gaussian
