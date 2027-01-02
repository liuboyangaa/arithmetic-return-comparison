import Gaussian.NativeShape

/-! The original density is phrased with positive Weil degree
and trivial SU(2). Invert the open set to obtain our negative-degree
prediction. Unbounded log norm forces infinitely many rational primes. -/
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

open GeneralLinearForms.Unique (componentMapKernel)
variable (s : Shape.Splitting L)

theorem frob_inverse (w : WeilGroup p) (d : WeilGroup.deg w = 1) (y : s.G) :
    (splitClock s).frobenius p (y * (s.f (L.fin p.val (w,1))).2⁻¹ * y⁻¹) := by
  let F := original L
  let σ := res (F.emb p) w⁻¹
  have k : Deg (F.datum.P p) p σ (-1) :=
    signed_degree.mpr ⟨w⁻¹,by simp [d],rfl⟩
  refine ⟨σ,1,k,isConj_iff.mpr ⟨y,?_⟩⟩
  have a : (F.datum.w p σ * F.datum.s p 1 : F.datum.Z) =
      (L.fin p.val (w,1))⁻¹ := by
    rw [map_one,mul_one,← map_inv]
    change L.fin p.val (Realization.decode (F.emb p) (res (F.emb p) w⁻¹),1) =
      L.fin p.val (w⁻¹,(1 : S3)⁻¹)
    rw [decode_res,inv_one]
    rfl
  rw [a]
  change y * (s.f (L.fin p.val (w,1))⁻¹).2 * y⁻¹ = _
  rw [map_inv,Prod.snd_inv]

theorem shape_dense : DensePlaces (splitClock s) := by
  intro O o e
  rw [frequently_cofinite_iff_infinite]
  intro fin
  obtain ⟨B,t⟩ := (fin.image (fun p : Nat.Primes => Real.log p.val)).bddAbove
  have a : IsOpen (Inv.inv ⁻¹' O) := o.preimage continuous_inv
  have b : (Inv.inv ⁻¹' O).Nonempty := by
    obtain ⟨y,k⟩ := e
    exact ⟨y⁻¹,show y⁻¹⁻¹ ∈ O by rwa [inv_inv]⟩
  obtain ⟨r,q,p,hp,w,y,d,l,u⟩ := ((eventually_gt_atTop (B+1)).and
    (s.dense _ 1 a b one_pos)).exists
  let j : Nat.Primes := ⟨p,hp.out⟩
  have f := frob_inverse s (p := j) w d y
  have m : y * (s.f (L.fin p (w,1))).2⁻¹ * y⁻¹ ∈ O := by
    change (y * (s.f (L.fin p (w,1))).2 * y⁻¹)⁻¹ ∈ O at u
    simpa only [mul_inv_rev,inv_inv,mul_assoc] using u
  have g : Real.log p ≤ B := t ⟨j,⟨_,m,f⟩,rfl⟩
  linarith [(abs_lt.mp l).1]

end WeilDescent.Native
end ReturnComparison.Gaussian
