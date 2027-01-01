import Gaussian.Cyclotomic
import GaussianModel.Foundations.Motives.Conductors.EulerFactors

/-! One direction of the Euler-factor comparison, including ramification.
A local element hitting a subgroup provides a positive ideal-power term.
No equality on the set of raw sheets is used. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory ShtukaTheory.Abelian.Reference NumberField IsDedekindDomain
open GaussianFoundations.HeckeCharacters₂ GaussianFoundations.Statement
open GaussianFoundations.Motives.Conductors (exists_degree mangoldt_one)
open scoped Classical

variable {v : AlgebraicPrime} {g : GalQ} {j : ℕ}

theorem power_residue (hp : v.p.Prime) (h : g ∈ slice (localGroup v hp) j)
    {x : Qbar} (hx : IsIntegral ℤ x) : v.abs (g x - x ^ v.p ^ j) < 1 := by
  have a := (mem_local hp).mp h
  rw [zpow_natCast] at a
  have b := a.2 x hx
  have e : v.abs (g x - (v.frob ^ j) x) < 1 := by
    have k : v.frob ^ j • v = v := by simpa using frob_zpow_fixed hp j
    rw [← fixed_abs k, map_sub, AlgEquiv.mul_apply,
      show (v.frob ^ j) ((v.frob ^ j)⁻¹ (g x)) = g x from (v.frob ^ j).apply_symm_apply _] at b
    exact b
  exact AlgebraicPrime.abs_sub_lt_trans hp e
    (Residue.frob_pow (AlgebraicPrime.isFrob_frob hp) j hx)

theorem conjugate_power (hp : v.p.Prime) (h : g ∈ slice (localGroup v hp) j)
    (a : GalQ) {x : Qbar} (hx : IsIntegral ℤ x) :
    (a • v).abs ((a * g * a⁻¹) x - x ^ v.p ^ j) < 1 := by
  simpa using power_residue hp h (isIntegral_gal a.symm hx)

theorem prime_power_witness (hp : v.p.Prime) (pos : 0 < j)
    (F : IntermediateField ℚ Qbar) [NumberField F]
    (hit : Hits (slice (localGroup v hp) j) F.fixingSubgroup) :
    (powers F (v.p ^ j)).Nonempty := by
  obtain ⟨g, hg, a, ha⟩ := hit
  have hpa : (a • v).p.Prime := hp
  let J := (a • v).ideal hpa
  let ρ := algebraMap (𝓞 F) (𝓞 Qbar)
  have mp : (v.p : 𝓞 F) ∈ J.comap ρ := by
    rw [Ideal.mem_comap, map_natCast]
    exact AlgebraicPrime.p_mem_ideal hpa
  let P : HeightOneSpectrum (𝓞 F) :=
    ⟨J.comap ρ, Ideal.comap_isPrime _ _, (Submodule.ne_bot_iff _).mpr
      ⟨v.p, mp, Nat.cast_ne_zero.mpr hp.ne_zero⟩⟩
  have := Fact.mk hp
  obtain ⟨d, norm, dvd, _⟩ := exists_degree hp P mp (ZMod v.p)
  have div : d ∣ j := by
    refine (dvd j).mpr fun y => ?_
    change y ^ v.p ^ j - y ∈ J.comap ρ
    rw [Ideal.mem_comap, map_sub, map_pow]
    have fix : (a * g * a⁻¹) (ρ y) = ρ y :=
      (IntermediateField.mem_fixingSubgroup_iff F _).mp ha _ (y.1.property)
    have l := conjugate_power hp hg a (ρ y).property
    erw [fix, (a • v).abs.map_sub] at l
    exact l
  obtain ⟨n, eq⟩ := div
  have hn : 0 < n := Nat.pos_of_mul_pos_left (eq ▸ pos : 0 < d * n)
  exact ⟨(P, ⟨n, hn⟩), mem_powers.mpr (by rw [eq, pow_mul, ← norm]; rfl)⟩

theorem ramified_positive (hp : v.p.Prime) (pos : 0 < j)
    (F : IntermediateField ℚ Qbar) [NumberField F]
    (hit : Hits (slice (localGroup v hp) j) F.fixingSubgroup) :
    0 < ((1 : Hecke F).mangoldt (v.p ^ j)).re := by
  rw [mangoldt_one, Complex.re_sum]
  refine Finset.sum_pos (fun x _ => ?_) (prime_power_witness hp pos F hit)
  rw [Complex.ofReal_re]
  exact Real.log_pos (by exact_mod_cast (isPrimePow_absNorm x.1).one_lt)

end ReturnComparison.Gaussian
