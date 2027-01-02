import Gaussian.NativeIntrinsic

/-! Transport of the original local data through a quotient of
the global group which still maps to the same absolute Galois group. -/

noncomputable section
namespace ReturnComparison.Gaussian
namespace Reduction
open GeneralLinearForms.Unique GaussianFoundations Function Set Filter Topology
open LocalLanglandsTheory Parameters Spectrum
open GaussianFoundations.Motives (GalQ)
open WeilDescent WeilDescent.Native
open scoped Classical
variable {D D' : LocalLanglandsTheory.Datum} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
  {A B : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [Group B] [TopologicalSpace B] [IsTopologicalGroup B]

structure Map (D : LocalLanglandsTheory.Datum) (B : Type) [Group B] [TopologicalSpace B] where
  q : D.Z →ₜ* B
  onto : Surjective q
  γ : B →ₜ* GQ
  lies (x) : γ (q x) = D.gal x

namespace Map
variable (f : Map D B)

def datum : LocalLanglandsTheory.Datum where
  Z := B
  gal := f.γ.toMonoidHom
  onto σ := by
    obtain ⟨x,e⟩ := D.onto σ
    exact ⟨_,(f.lies x).trans e⟩
  isOpen a := (Motives.GalQ.isOpen_apply a a).preimage f.γ.continuous
  P := D.P
  max := D.max
  w p σ := f.q (D.w p σ)
  w_mul p σ τ m n h k := by rw [D.w_mul _ _ _ m n h k,map_mul]
  w_gal p σ n h := (f.lies _).trans (D.w_gal p σ n h)
  w_cont p U h := by
    have c : Tendsto f.q (𝓝 1) (𝓝 1) := by simpa using f.q.continuous.tendsto 1
    exact D.w_cont p (f.q ⁻¹' U) (c h)
  s p := f.q.toMonoidHom.comp (D.s p)
  s_cont p := f.q.continuous.comp (D.s_cont _)
  s_gal p c := (f.lies _).trans (D.s_gal _ _)
  comm p σ n c h := (map_mul f.q _ _).symm.trans
    ((congrArg f.q (D.comm p σ n c h)).trans (map_mul _ _ _))
  e := D.e
  ι := f.q.toMonoidHom.comp D.ι
  ι_cont := f.q.continuous.comp D.ι_cont
  ι_gal u := (f.lies _).trans (D.ι_gal u)
  j := f.q D.j
  j_sq := (map_mul f.q _ _).symm.trans (congrArg f.q D.j_sq)
  j_conj u v h := (map_mul f.q _ _).symm.trans
    ((congrArg f.q (D.j_conj u v h)).trans (map_mul _ _ _))
  j_gal a := by
    change D.e (f.γ (f.q D.j) a) = _
    rw [f.lies]
    exact D.j_gal a

def π : D.Z →ₜ* f.datum.Z := f.q

theorem surj : Surjective f.π := f.onto

theorem gal (x) : f.datum.gal (f.π x) = D.gal x := f.lies x

theorem below (x) (p : Nat.Primes) : f.datum.prime p (f.π x) = D.prime p x := by
  unfold Datum.prime
  rw [gal]
  rfl

theorem local_map (p : Nat.Primes) (x : D.Z) (σ : GQ) (c : SU2) :
    f.datum.loc p (f.π x) σ c = f.π (D.loc p x σ c) := by
  rw [Datum.loc,gal,Datum.loc,map_mul,map_mul,map_mul,map_inv]
  rfl

end Map
end Reduction
end ReturnComparison.Gaussian
