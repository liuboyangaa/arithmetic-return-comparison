import Gaussian.GeometricMarks

/-! The closure of the return labels is the full decomposition group.
No density of the Frobenius powers in a residue group is assumed. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory NumberField IsDedekindDomain Finset MulAction
open scoped Classical
variable {v : AlgebraicPrime} (hp : v.p.Prime)
  (F : IntermediateField ℚ Qbar) [NumberField F]

theorem residue_transitive (x y : Fibre F)
    (same : RingHom.ker (residueSheet hp F x) = RingHom.ker (residueSheet hp F y)) :
    ∃ n : ℕ, residueSheet hp F (v.frob ^ n • x) = residueSheet hp F y := by
  let φ := residueSheet hp F x
  have : CharP (ResidueTarget v hp) v.p :=
    (CharP.charP_iff_prime_eq_zero hp).mpr (by
      simpa using Ideal.Quotient.eq_zero_iff_mem.mpr (AlgebraicPrime.p_mem_ideal hp))
  have m : (v.p : 𝓞 F) ∈ RingHom.ker φ := by simp
  let u : HeightOneSpectrum (𝓞 F) :=
    ⟨RingHom.ker φ,RingHom.ker_isPrime _,(Submodule.ne_bot_iff _).mpr
      ⟨v.p,m,Nat.cast_ne_zero.mpr hp.ne_zero⟩⟩
  obtain ⟨d,_,per,card⟩ := local_degree hp F u m
  let f (i : ℕ) := residueSheet hp F (v.frob ^ i • x)
  have inj : Set.InjOn f (range d : Set ℕ) := by
    simpa [f] using (reduction_period hp F (d := d) x per)
  have e : (range d).image f = atIdeal hp F u.asIdeal := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => mem_filter.mpr
      ⟨(mem_reductions hp F _).mpr ⟨_,rfl⟩,residue_power_ker hp F x i⟩)
    change #(atIdeal hp F u.asIdeal) ≤ #((range d).image f)
    rw [card,card_image_of_injOn inj,card_range]
  have k : residueSheet hp F y ∈ (range d).image f := by
    rw [e]
    exact mem_filter.mpr ⟨(mem_reductions hp F _).mpr ⟨_,rfl⟩,same.symm⟩
  obtain ⟨n,_,a⟩ := mem_image.mp k
  exact ⟨n,a⟩

theorem decomposition_approx {g : GalQ} (h : g • v = v) :
    ∃ (n : ℕ) (a : GalQ), a ∈ slice (localGroup v hp) n ∧ a⁻¹ * g ∈ F.fixingSubgroup := by
  have e : RingHom.ker (residueSheet hp F (↑(1 : GalQ))) =
      RingHom.ker (residueSheet hp F (↑g)) := by
    rw [residue_mk,residue_mk]
    ext y
    let b := algebraMap (𝓞 F) (𝓞 Qbar) y
    change Ideal.Quotient.mk (v.ideal hp) ((1 : GalQ) • b) = 0 ↔
      Ideal.Quotient.mk (v.ideal hp) (g • b) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.Quotient.eq_zero_iff_mem,one_smul]
    change v.abs b.val < 1 ↔ v.abs (g b.val) < 1
    rw [fixed_abs h]
  obtain ⟨n,k⟩ := residue_transitive hp F _ _ e
  obtain ⟨i,b⟩ := (residue_orbit hp F _ _).mp k
  refine ⟨n,i.val * v.frob ^ n,?_,?_⟩
  · simpa using slice_mul (D := localGroup v hp)
      (show i.val ∈ slice (localGroup v hp) 0 from i.property) (frob_slice hp n)
  · rw [← mul_smul] at b
    change (↑((i.val * v.frob ^ n) * 1) : Fibre F) = ↑g at b
    rw [mul_one] at b
    exact QuotientGroup.eq.mp b

open Topology

theorem closed_decomposition (w : AlgebraicPrime) :
    IsClosed (stabilizer GalQ w : Set GalQ) := by
  have e : (stabilizer GalQ w : Set GalQ) =
      ⋂ b : Qbar, {g : GalQ | (g • w).abs b = w.abs b} := by
    ext g
    simp only [SetLike.mem_coe,mem_stabilizer_iff,Set.mem_iInter,Set.mem_ofPred_eq]
    exact ⟨fun h x => by rw [h],fun h => AlgebraicPrime.ext rfl (AbsoluteValue.ext h)⟩
  rw [e]
  exact isClosed_iInter fun b =>
    ((AlgebraicPrime.locConst_abs b).isLocallyConstant w).isClosed_fiber _

theorem dense_return_labels :
    closure (⋃ n : ℕ, slice (localGroup v hp) n) =
      (stabilizer GalQ v : Set GalQ) := by
  apply Set.Subset.antisymm
  · exact closure_minimal (Set.iUnion_subset fun _ _ m => local_fixed hp m)
      (closed_decomposition v)
  intro g h
  refine mem_closure_iff_nhds.mpr fun U k => ?_
  obtain ⟨K,_,_,s⟩ := GaussianFoundations.Motives.GalQ.exists_field
    ((continuous_const_mul g).tendsto' 1 g (mul_one g) k)
  obtain ⟨n,a,r,t⟩ := decomposition_approx hp K h
  exact ⟨a,by simpa [mul_assoc] using s (inv_mem t),Set.mem_iUnion.mpr ⟨n,r⟩⟩

end ReturnComparison.Gaussian
