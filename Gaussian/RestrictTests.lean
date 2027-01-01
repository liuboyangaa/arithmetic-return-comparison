import Gaussian.AllLifts

/-! Restriction of local tests and character tables along an arbitrary
number-field embedding, with the full residue-degree multiplier. -/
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

open Maass.Legs (primesAbove mem_primesAbove eventually_primesAbove exists_pnorm_eq_pow)
variable {χ : positive (fieldGroup D ε)} {ψ : positive (fieldGroup D' ε)}

variable {L : Type} [Field L] [NumberField L] {η : L →+* Qb} {ι : K →+* L}

def lower (ι : K →+* L) (v : Pl L) : Pl K := letI := ι.toAlgebra; v.under (𝓞 K)
def multiplier (ι : K →+* L) (v : Pl L) : ℕ :=
  letI := ι.toAlgebra
  v.asIdeal.inertiaDeg (𝓞 K)

theorem lower_norm (ι : K →+* L) (v : Pl L) :
    v.asIdeal.absNorm = (lower ι v).asIdeal.absNorm ^ multiplier ι v := by
  let := ι.toAlgebra
  have : v.asIdeal.LiesOver (lower ι v).asIdeal := ⟨rfl⟩
  exact (Ideal.absNorm_pow_inertiaDeg ..).symm

theorem restrict_degree (ι : K →+* L) (s : Test η) :
    Deg s.P (lower ι s.v).asIdeal.absNorm s.σ (-(multiplier ι s.v * s.m : ℕ)) := by
  have k := s.degree
  rw [lower_norm ι s.v] at k
  obtain ⟨a,b,e,m⟩ := k
  refine ⟨multiplier ι s.v * a, multiplier ι s.v * b,?_,?_⟩
  · push_cast
    rw [← mul_sub,← e,mul_neg]
  · simp only [pow_mul]; exact m

def Test.down (s : Test η) (ι : K →+* L) (h : η.comp ι = ε) : Test ε where
  v := lower ι s.v
  p := s.p
  P := s.P
  mx := s.mx
  lies := s.lies
  below a := by rw [← h]; exact s.below (RingOfIntegers.mapRingHom ι a)
  σ := s.σ
  fixes a := by rw [← h]; exact s.fixes (ι a)
  m := multiplier ι s.v * s.m
  degree := restrict_degree ι s
  c := s.c

def embed (D : Datum) (ι : K →+* L) (h : η.comp ι = ε) : fieldGroup D η →ₜ* fieldGroup D ε :=
  ⟨Subgroup.inclusion (fun _ m a => by rw [← h]; exact m (ι a)),
    continuous_subtype_val.subtype_mk _⟩

def restrictChars (D : Datum) (ι : K →+* L) (h : η.comp ι = ε) :
    positive (fieldGroup D ε) →+* positive (fieldGroup D η) where
  toFun χ := ⟨χ.val ∘ embed D ι h,χ.property.imp fun _ k =>
    k.comp (embed D ι h).toMonoidHom (embed D ι h).continuous⟩
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem down_value (D : Datum) (s : Test η) (h : η.comp ι = ε) :
    (s.down ι h).value D = embed D ι h (s.value D) := rfl

theorem restrict_eq (ι : K →+* L) (h : η.comp ι = ε)
    (r : recording D ε χ = recording D' ε ψ) :
    recording D η (restrictChars D ι h χ) = recording D' η (restrictChars D' ι h ψ) :=
  recordings_eq.mpr ((recordings_eq.mp r).mono fun _ l s e =>
    l (s.down ι h) e)

theorem restrict_compatible (ι : K →+* L) (h : η.comp ι = ε)
    (k : Correspondence D' η) {e : Matching D D' ε} {f : Matching D D' η}
    (r : Preserves e) (t : Preserves f) (χ : positive (fieldGroup D ε)) :
    f (restrictChars D ι h χ) = restrictChars D' ι h (e χ) :=
  recording_injective k ((t _).trans (restrict_eq ι h (r χ).symm))

end Parameters

end ReturnComparison.Gaussian
