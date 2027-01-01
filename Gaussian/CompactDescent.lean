import Gaussian.RationalComplete

/-! Descend a joint compact witness for an entire field of operators.
A single element of S must work for every operator on a given row. -/
noncomputable section
namespace ReturnComparison.Gaussian
open AbelianMotives AbelianMotives.BaseExistence₄
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives
open GaussianFoundations.Integers (Cover Realisation placesOver)
open MeasureTheory Filter LanglandsGroupTheory Topology
open ShtukaTheory.ModelOverPrimes
open Grand (Arith thetaCode matrices)
open Maass RankTwoForms.Planes
open GaussianFoundations.Motives.GaloisCurveConstruction
open GaussianFoundations.Galois
open GaussianFoundations.Integers.Absolute
namespace Independent
variable {L Ω : Lin} [World L] [World Ω] {Z Y : Flow} {Θ : Integers.Theta L}
    {N : Cover Θ Z} {φ : Ext L Ω} {J : Cover (Θ.map φ.weak) Y}
    {γ : Z →ₜ* ShtukaTheory.GalQ}

open Set
variable [Sheaves Ω] [Places Ω] {P : Lin} [World P] [Sheaves P] [Places P]

def fixes (φ : Ext L Ω) (N : Cover Θ Z) (v : Ω.Place) (z : Z) : Prop :=
  ∀ (ι : Type) [Finite ι] (B : L.Sub ι), N.field B →
    val v (φ (N.act z B)) = val v (φ B)

theorem compact_descent (D : PrimeDivisors Ω Nat.Primes) (p : Nat.Primes)
    (f : Ext Ω P) {S : Set Z} (s : IsCompact S)
    (a : ∀ᵐ v ∂placesOver (f.weak.primes D) p, ∃ z ∈ S, fixes (f.comp φ) N v z) :
    ∀ᵐ v ∂placesOver D p, ∃ z ∈ S, fixes φ N v z := by
  let I := Σ' (ι : Type) (_ : Finite ι) (B : L.Sub ι), N.field B
  let Q (v : Ω.Place) : I → Set Z := fun ⟨_,_,B,_⟩ =>
    {z | val v (φ (N.act z B)) = val v (φ B)}
  have : Nonempty I := ⟨Unit,inferInstance,⊤,by simp⟩
  have d (i j : I) : ∃ k, ∀ v, Q v k ⊆ Q v i ∩ Q v j := by
    obtain ⟨ι,_,B,b⟩ := i
    obtain ⟨κ,_,C,c⟩ := j
    refine ⟨⟨_,inferInstance,_,N.field.prod b c⟩,fun v z (h : _ = _) => ?_⟩
    rw [← dist_eq_zero,PHom.map_prod _ b c,Lax.map_prod,Lax.map_prod,Lax.map_prod,
      Lax.map_prod,dist_prod,add_eq_zero_iff_of_nonneg dist_nonneg dist_nonneg] at h
    exact h.imp dist_eq_zero.mp dist_eq_zero.mp
  have o (i : I) : IsOpen {v | ¬∃ z ∈ S, z ∈ Q v i} := by
    obtain ⟨ι,_,B,b⟩ := i
    exact (Integers.isClosed_exists_val s (φ.continuous.comp (N.act.continuous b)) (φ B)).isOpen_compl
  refine nonpos_iff_eq_zero.mp ((measure_mono fun v h => ?_).trans
    (Integers.placesOver_iUnion_le D p (U := fun i => {v | ¬∃ z ∈ S, z ∈ Q v i})
      o (fun i j => (d i j).imp fun k b =>
        ⟨fun v => mt (.imp fun _ => .imp_right fun l => (b v l).1),
        fun v => mt (.imp fun _ => .imp_right fun l => (b v l).2)⟩) ?_))
  · by_contra n
    have c : ∀ i, IsClosed (Q v i) := fun ⟨_,_,B,b⟩ =>
      isClosed_eq ((val v).continuous.comp (φ.continuous.comp
        (N.act.continuous b))) continuous_const
    obtain ⟨i,e⟩ := s.elim_directed_family_closed (Q v) c (by
      rw [Set.disjoint_left]
      exact fun z m k => h ⟨z,m,fun ι _ B b => mem_iInter.mp k ⟨ι,‹_›,B,b⟩⟩)
      fun i j => (d i j).imp fun k t => subset_inter_iff.mp (t v)
    exact n (mem_iUnion.mpr ⟨i,fun ⟨z,m,k⟩ => Set.disjoint_left.mp e m k⟩)
  · rintro ⟨ι,_,B,b⟩
    refine (Integers.placesOver_exists_ext f.weak D p s
      (φ.continuous.comp (N.act.continuous b)) (φ B)).symm.le.trans ?_
    exact (measure_mono (fun v n ⟨z,t,k⟩ => n ⟨z,t,k ι B b⟩)).trans_eq a

end Independent

end ReturnComparison.Gaussian
