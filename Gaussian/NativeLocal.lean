import Gaussian.NativeFinite

/-! Native positive powers correspond to the inverse of the
negative-degree test. The equality is for every lift, every power
including zero, and every SU(2) argument. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent.Native
open GaussianFoundations GaussianFoundations.Ideles
open QuaternionForms QuaternionForms.Weil QuaternionForms.Weil.Numbers
open GeneralLinearForms.MainStatements₂
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open GeneralLinearForms.Unique (Cpt Der Hilbert)
open RamanujanSelberg (Pl q)
open LocalLanglandsTheory NumberField Filter Function
open Parameters Realization Spectrum
open scoped Classical Pointwise ComplexConjugate
variable {W : Candidate} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
    {L M : Langlands} {A B : Cpt} {v : Pl K} {p : Nat.Primes} {n d m : ℕ}
    {P : Isobaric K} {x : L.Z} {σ : GQ}

theorem positive_value (a : FiniteLaws L K)
    {z : L.Z} {g : WeilDeligne p.val}
    {b : Multiset ℂ} (r : Satake P v b)
    (k : z ∈ L.sub i) (l : L.IsPlace (shift (original L) x i) p.val v)
    (y : x * z * x⁻¹ = L.fin p.val g) (d : HasDegree v g⁻¹ m) :
    L.χ i P z⁻¹ = powerSum m b := by
  let j := shift (original L) x i
  have t : x * z⁻¹ * x⁻¹ = L.fin p.val g⁻¹ := by
    rw [map_inv,← y];group
  have u : L.fin p.val g⁻¹ ∈ L.sub j := by
    rw [← t]
    exact conjugate_native (inv_mem k)
  have s : L.χ j P (x * z⁻¹ * x⁻¹) = L.χ i P z⁻¹ := (a.bijection i).move P x z⁻¹
  rw [t] at s
  exact s.symm.trans (((a.finite j p.val v P l).unramified b).mp r g⁻¹ m u d)

theorem native_translate (h : (original L).datum.Weil i v p x σ (-(m : ℤ))) (c : SU2) :
    ∃ g : WeilDeligne p.val, Mul.mul (α := L.Z) x ((original L).datum.loc p x σ c) * x⁻¹ = L.fin p.val g ∧
      HasDegree v g⁻¹ m := by
  have q := residue_norm h
  have k := move_degree.mp ((scaled_degree q).mp h.2.2)
  obtain ⟨w,d,e⟩ := signed_degree.mp k
  let g : WeilGroup p × S3 := (w,Lie.S3.equivSU2.symm c)
  exact ⟨g,conjugate_loc (F := original L) (g := g) e (Lie.S3.equivSU2.apply_symm_apply c),
    native_inverse_degree (g := g) q d⟩

theorem native_place (h : (original L).datum.Weil i v p x σ (-(m : ℤ))) :
    L.IsPlace (shift (original L) x i) p.val v :=
  shift_place (F := original L) (i := i) (p := p) h

theorem native_at_inverse (a : FiniteLaws L K)
    (h : (original L).datum.Weil i v p x σ (-(m : ℤ))) (c : SU2)
    {b : Multiset ℂ} (r : Satake P v b) :
    L.χ i P (Inv.inv (α := L.Z) ((original L).datum.loc p x σ c)) = powerSum m b := by
  obtain ⟨g,y,d⟩ := native_translate (L := L) (x := x) h c
  let z : L.Z := (original L).datum.loc p x σ c
  have j : z ∈ L.sub i := (mem_native (L := L) (i := i)).mpr (loc_in_field h c)
  have w := native_place (L := L) (x := x) h
  exact positive_value (L := L) (i := i) (z := z) (p := p) (x := x) (m := m) (g := g) a r j w y d

end WeilDescent.Native
end ReturnComparison.Gaussian
