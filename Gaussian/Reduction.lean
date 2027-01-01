import Gaussian.Distribution
import ClassMass

/-! The finite set of reductions is the set of inertia orbits, even
for a non-normal field and a ramified prime. Its endomorphism is the
actual p-power map. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory NumberField Set
open GaussianFoundations.Motives.Arithmetic (exists_comp_eq)
open scoped Classical

variable {v : AlgebraicPrime} (hp : v.p.Prime)
  (F : IntermediateField ℚ Qbar) {g : GalQ} {n : ℕ}

abbrev ResidueTarget (v : AlgebraicPrime) (hp : v.p.Prime) := 𝓞 Qbar ⧸ v.ideal hp
abbrev Fibre (F : IntermediateField ℚ Qbar) := GalQ ⧸ F.fixingSubgroup

def reductionAt (a : GalQ) : 𝓞 F →+* ResidueTarget v hp :=
  ((red v hp).comp (MulSemiringAction.toRingHom GalQ (𝓞 Qbar) a)).comp
    (algebraMap (𝓞 F) (𝓞 Qbar))

theorem reduction_congr {a b : GalQ} (e : (a : Fibre F) = b) :
    reductionAt hp F a = reductionAt hp F b := by
  have m := QuotientGroup.eq.mp e
  refine RingHom.ext fun x => congrArg (red v hp) (RingOfIntegers.ext ?_)
  exact (a.symm_apply_eq.mp (show a.symm (b x) = x from m x.val)).symm

def residueSheet (x : Fibre F) := reductionAt hp F x.out

theorem residue_mk (a : GalQ) : residueSheet hp F (a : Fibre F) = reductionAt hp F a :=
  reduction_congr hp F (Quotient.out_eq _)

abbrev localInertia (hp : v.p.Prime) := inertia (localGroup v hp)

theorem residue_step (k : g ∈ slice (localGroup v hp) n) (x : Fibre F) (y : 𝓞 F) :
    residueSheet hp F (g • x) y = residueSheet hp F x y ^ v.p ^ n := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
  change residueSheet hp F (↑(g * a)) y = _
  rw [residue_mk,residue_mk]
  change red v hp ((g * a) • algebraMap (𝓞 F) (𝓞 Qbar) y) = _
  rw [mul_smul,red_power hp k]
  rfl

theorem residue_orbit (x y : Fibre F) :
    residueSheet hp F x = residueSheet hp F y ↔
      ∃ i : localInertia hp, i.val • x = y := by
  constructor
  · obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective y
    rw [residue_mk,residue_mk]
    intro e
    let ψ (g : GalQ) := (red v hp).comp (MulSemiringAction.toRingHom _ (𝓞 Qbar) g)
    have s g : Function.Surjective (ψ g) :=
      Ideal.Quotient.mk_surjective.comp (MulAction.surjective g)
    obtain ⟨τ,t,u⟩ := exists_comp_eq (InfiniteGalois.fixingSubgroup_isClosed F)
      (s a) (s b) fun z f =>
        RingHom.congr_fun e ⟨⟨z,(InfiniteGalois.fixedField_fixingSubgroup F).le
          fun g => congrArg Subtype.val (f g g.2)⟩,
          (isIntegral_algebraMap_iff (B := Qbar)).mp z.2⟩
    have m : b * (a * τ)⁻¹ ∈ localInertia hp := by
      apply (local_inertia hp).mpr
      refine ⟨hp,fun z hz => ?_⟩
      let w : 𝓞 Qbar := ⟨z,hz⟩
      have r : red v hp ((b * (a * τ)⁻¹) • w) = red v hp w := by
        simpa [ψ,mul_smul] using (u ((a * τ)⁻¹ • w)).symm
      exact Ideal.Quotient.eq.mp r
    refine ⟨⟨_,m⟩,QuotientGroup.eq.mpr ?_⟩
    change ((b * (a * τ)⁻¹) * a)⁻¹ * b ∈ F.fixingSubgroup
    convert t using 1
    group
  · rintro ⟨i,rfl⟩
    have e : i.val ∈ slice (localGroup v hp) ((0 : ℕ) : ℤ) := i.property
    exact RingHom.ext fun y => by rw [residue_step hp F e]; simp

theorem frob_slice (hp : v.p.Prime) (j : ℕ) :
    v.frob ^ j ∈ slice (localGroup v hp) j := by
  simpa using slice_pow ((local_first hp).mpr (AlgebraicPrime.isFrob_frob hp)) j

theorem residue_surj_kernel [NumberField F] (J : Ideal (𝓞 F)) [J.IsPrime]
    (m : (v.p : 𝓞 F) ∈ J) : ∃ x : Fibre F, RingHom.ker (residueSheet hp F x) = J := by
  obtain ⟨⟨U,_,lie⟩⟩ := J.nonempty_primesOver (S := 𝓞 Qbar)
  have pm : (v.p : 𝓞 Qbar) ∈ U := by
    simpa only [map_natCast] using (Ideal.mem_of_liesOver U J v.p).mp m
  obtain ⟨w,ew,h⟩ := AlgebraicPrime.exists_of_ideal hp U pm
  obtain ⟨a,rfl⟩ := AlgebraicPrime.exists_smul_eq ew.symm
  refine ⟨(a⁻¹ : GalQ), ?_⟩
  rw [residue_mk]
  ext y
  rw [RingHom.mem_ker,Ideal.mem_of_liesOver U J,h]
  change Ideal.Quotient.mk (v.ideal hp) (a⁻¹ • algebraMap (𝓞 F) (𝓞 Qbar) y) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem]
  rfl

theorem residue_power_ker (x : Fibre F) (n : ℕ) :
    RingHom.ker (residueSheet hp F (v.frob ^ n • x)) =
      RingHom.ker (residueSheet hp F x) := by
  ext y
  simp only [RingHom.mem_ker,residue_step hp F (frob_slice hp n)]
  exact ⟨fun h => of_not_not (fun k => pow_ne_zero _ k h),fun h => by
    rw [h,zero_pow (pow_ne_zero _ hp.ne_zero)]⟩

theorem fixed_reduction (φ : 𝓞 F →+* ResidueTarget v hp) (n : ℕ) :
    (∀ y, φ y ^ v.p ^ n = φ y) ↔ ∀ y, y ^ v.p ^ n - y ∈ RingHom.ker φ := by
  simp only [RingHom.mem_ker,map_sub,map_pow,sub_eq_zero]

theorem reduction_period {d : ℕ} (x : Fibre F)
    (per : ∀ n : ℕ, d ∣ n ↔
      ∀ y, y ^ v.p ^ n - y ∈ RingHom.ker (residueSheet hp F x)) :
    Set.InjOn (fun i : ℕ => residueSheet hp F (v.frob ^ i • x)) (Set.Iio d) := by
  have test {a b : ℕ} (l : a < b) (m : b < d)
      (e : residueSheet hp F (v.frob ^ a • x) =
        residueSheet hp F (v.frob ^ b • x)) : False := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l.le
    have dv : d ∣ k := by
      rw [per,← residue_power_ker hp F x a,← fixed_reduction]
      intro y
      rw [← residue_step hp F (frob_slice hp k),← mul_smul, ← pow_add,add_comm k,← e]
    exact (Nat.le_of_dvd (by omega) dv).not_gt (by omega)
  intro a ma b mb e
  exact le_antisymm (le_of_not_gt fun h => test h ma e.symm)
    (le_of_not_gt fun h => test h mb e)

end ReturnComparison.Gaussian
