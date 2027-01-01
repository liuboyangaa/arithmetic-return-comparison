import Gaussian.Reduction

/-! The local Euler coefficient at ramified primes. Count distinct
reductions, not raw embeddings. A power over an ideal of norm p^f
contributes exactly f reductions. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory NumberField IsDedekindDomain Finset
open GaussianFoundations.HeckeCharacters₂ GaussianFoundations.Statement
open GaussianFoundations.Motives.Conductors (mangoldt_one exists_degree)
open scoped Classical

variable {v : AlgebraicPrime} (hp : v.p.Prime)
  (F : IntermediateField ℚ Qbar) [NumberField F] {j : ℕ}

def reductions : Finset (𝓞 F →+* ResidueTarget v hp) :=
  have : Finite (Fibre F) := F.fixingSubgroup.quotient_finite_of_isOpen F.fixingSubgroup_isOpen
  (Set.finite_range (residueSheet hp F)).toFinset

theorem mem_reductions (φ : 𝓞 F →+* ResidueTarget v hp) :
    φ ∈ reductions hp F ↔ ∃ x, residueSheet hp F x = φ := by
  rw [reductions,Set.Finite.mem_toFinset]
  rfl

def atIdeal (J : Ideal (𝓞 F)) := (reductions hp F).filter fun φ => RingHom.ker φ = J

theorem local_degree (u : HeightOneSpectrum (𝓞 F))
    (m : (v.p : 𝓞 F) ∈ u.asIdeal) :
    ∃ d : ℕ, u.asIdeal.absNorm = v.p ^ d ∧
      (∀ n : ℕ, d ∣ n ↔ ∀ y, y ^ v.p ^ n - y ∈ u.asIdeal) ∧
      #(atIdeal hp F u.asIdeal) = d := by
  have : CharP (ResidueTarget v hp) v.p :=
    (CharP.charP_iff_prime_eq_zero hp).mpr (by
      simpa using Ideal.Quotient.eq_zero_iff_mem.mpr (AlgebraicPrime.p_mem_ideal hp))
  obtain ⟨d,e,t,le⟩ := exists_degree hp u m (ResidueTarget v hp)
  refine ⟨d,e,t,le_antisymm (le _ fun _ h => (mem_filter.mp h).2) ?_⟩
  obtain ⟨x,k⟩ := residue_surj_kernel hp F u.asIdeal m
  have a := reduction_period hp F (d := d) x (by rwa [k])
  have inj : Set.InjOn (fun i : ℕ => residueSheet hp F (v.frob ^ i • x))
      (range d : Set ℕ) := by simpa using a
  conv_lhs => rw [← card_range d, ← card_image_of_injOn inj]
  refine card_le_card (image_subset_iff.mpr fun i _ => mem_filter.mpr ?_)
  exact ⟨(mem_reductions hp F _).mpr ⟨_,rfl⟩,(residue_power_ker hp F x i).trans k⟩

def fixedResidues (j : ℕ) :=
  (reductions hp F).filter fun φ => ∀ y, φ y ^ v.p ^ j = φ y

theorem power_ideal {x : Power F} (m : x ∈ powers F (v.p ^ j)) :
    (v.p : 𝓞 F) ∈ x.1.asIdeal := by
  have eq := mem_powers.mp m
  exact x.1.2.mem_of_pow_mem j (by
    rw [← Nat.cast_pow,← eq,size,Nat.cast_pow]
    exact Ideal.pow_mem_of_mem _ (Ideal.absNorm_mem _) _ x.2.pos)

theorem residue_partition (n : 0 < j) :
    fixedResidues hp F j =
      (powers F (v.p ^ j)).biUnion (fun x => atIdeal hp F x.1.asIdeal) := by
  ext φ
  rw [fixedResidues,mem_filter,mem_biUnion]
  constructor
  · rintro ⟨r,h⟩
    have : CharP (ResidueTarget v hp) v.p :=
      (CharP.charP_iff_prime_eq_zero hp).mpr (by
        simpa using Ideal.Quotient.eq_zero_iff_mem.mpr (AlgebraicPrime.p_mem_ideal hp))
    have m : (v.p : 𝓞 F) ∈ RingHom.ker φ := by simp
    let u : HeightOneSpectrum (𝓞 F) :=
      ⟨RingHom.ker φ,RingHom.ker_isPrime _,(Submodule.ne_bot_iff _).mpr
        ⟨v.p,m,Nat.cast_ne_zero.mpr hp.ne_zero⟩⟩
    obtain ⟨d,b,t,_⟩ := local_degree hp F u m
    obtain ⟨k,rfl⟩ := (t j).mpr ((fixed_reduction hp F φ j).mp h)
    refine ⟨(u,⟨k,Nat.pos_of_mul_pos_left n⟩),mem_powers.mpr ?_,mem_filter.mpr ⟨r,rfl⟩⟩
    rw [pow_mul,← b]
    rfl
  · rintro ⟨x,m,k⟩
    obtain ⟨r,e⟩ := mem_filter.mp k
    obtain ⟨d,b,t,_⟩ := local_degree hp F x.1 (power_ideal F m)
    have l : d * x.2.val = j := Nat.pow_right_injective hp.two_le
      (by simp only [pow_mul,← b]; exact mem_powers.mp m)
    refine ⟨r,?_⟩
    rw [fixed_reduction,e,← t]
    exact ⟨_,l.symm⟩

theorem powers_disjoint :
    Set.PairwiseDisjoint (powers F (v.p ^ j) : Set (Power F))
      (fun x => atIdeal hp F x.1.asIdeal) := by
  intro x mx y my ne
  refine disjoint_left.mpr fun φ a b => ne ?_
  have k : x.1.asIdeal = y.1.asIdeal :=
    (mem_filter.mp a).2.symm.trans (mem_filter.mp b).2
  refine Prod.ext (HeightOneSpectrum.ext k) (PNat.eq ?_)
  apply Nat.pow_right_injective (isPrimePow_absNorm y.1).one_lt
  change y.1.asIdeal.absNorm ^ x.2.val = y.1.asIdeal.absNorm ^ y.2.val
  exact (show y.1.asIdeal.absNorm ^ x.2.val = v.p ^ j from by
    rw [← k]; exact mem_powers.mp mx).trans (mem_powers.mp my).symm

theorem ramified_euler (n : 0 < j) :
    (1 : Hecke F).mangoldt (v.p ^ j) = Real.log v.p * #(fixedResidues hp F j) := by
  rw [mangoldt_one,residue_partition hp F n,card_biUnion (powers_disjoint hp F),
    Nat.cast_sum,mul_sum]
  refine sum_congr rfl fun x m => ?_
  obtain ⟨d,h,_,c⟩ := local_degree hp F x.1 (power_ideal F m)
  rw [c,h,Nat.cast_pow,Real.log_pow]
  push_cast
  ring

end ReturnComparison.Gaussian
