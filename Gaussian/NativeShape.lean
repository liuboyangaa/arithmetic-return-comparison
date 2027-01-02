import Gaussian.NativeLabels

/-! A source splitting yields a normalized clock and the compact
component condition, without a postulated clock or connectedness
on a newly constructed compact factor. -/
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

def factor : Cpt := { G := s.G }

def splitClock : Parameters.Clock (original L).datum (factor s) where
  f := s.f
  γ := L.gal.comp (intoCompact s.f)
  gal := split_gal s.f L.gal
  modulus p σ n c k := by
    let F := original L
    let w := Realization.decode (F.emb p) σ
    have e : F.datum.w p σ * F.datum.s p c = F.adic p (w,Lie.S3.equivSU2.symm c) := by
      change F.adic p (w,1) * F.adic p (1,Lie.S3.equivSU2.symm c) = _
      rw [← map_mul];simp
    rw [e]
    exact (s.fin p.val (w,Lie.S3.equivSU2.symm c)).trans
      (congrArg (fun t : ℤ => (t : ℝ) * Real.log p) (decodes (ι := F.emb p) k).1)

theorem shape_over (S : Parameters.Clock (original L).datum A) (a : Shape.Shape L) :
    GeneralLinearForms.Unique.Over S.γ := by
  refine ⟨S.onto,?_⟩
  let f : L.Z → A := fun z => (S.f z).2
  have t : (componentMapKernel S.γ : Set A) = f '' connectedComponent 1 := by
    ext x
    constructor
    · intro b
      have e : S.γ x = 1 := b
      obtain ⟨z,d⟩ := S.f.surjective (1,x)
      have g : f z = x := congrArg Prod.snd d
      refine ⟨z,(a.components z).mp ?_,g⟩
      exact (S.gal z).symm.trans ((congrArg S.γ g).trans e)
    · rintro ⟨z,b,rfl⟩
      exact (S.gal z).trans ((a.components z).mpr b)
  rw [t]
  have m : Continuous f := S.f.continuous.snd
  exact isConnected_connectedComponent.image _ m.continuousOn

end WeilDescent.Native
end ReturnComparison.Gaussian
