import Gaussian.EvaluatedMark
import GaussianModel.Foundations.Integers.AbsoluteGalois.Main

/-! Along the original countably complete copy filter, all mixed
moments of evaluated ranks are eventually preserved. The tensor
argument adapts Integers.joint_law to partial maps in the reverse
direction, for which only the first moments are given. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory Filter Topology Set BoundedContinuousFunction
open GaussianFoundations GaussianFoundations.Integers
open GaussianFoundations.Lin.Sub GaussianFoundations.Places
open GaussianFoundations.Motives.GaloisCurveConstruction
open scoped ENNReal

namespace Transfer
variable {Λ Ω : Lin} [World Λ] [World Ω] [Sheaves Λ] [Places Λ] [Sheaves Ω] [Places Ω]
  {ι κ T : Type} [Finite ι] [Finite κ] {P : Set Site}
  (φ : Ext Λ Ω) (D : PrimeDivisors Λ Nat.Primes) (p : Nat.Primes)

omit [Sheaves Λ] [Places Λ] [Sheaves Ω] [Places Ω] in
theorem on_copy (c : Copy Ω Λ) {X : Ω.Sub ι} (d : c.dom X) (h : On P X) :
    On P (c X) := by
  obtain ⟨U,s,l,k⟩ := h
  exact ⟨U,s,l,fun g a => (c.map_perm g d).symm.trans (congrArg (fun Y : Ω.Sub ι => c Y) (k g a))⟩

theorem rank_dist {β : Type*} [Lattice β] [OrderBot β] [RankLattice β] (x y : β) :
    rk (x ⊓ y) = (rk x + rk y - dist x y) / 2 := by
  rw [dist_eq_rk]
  linarith [rk_sup_add_inf x y]

omit [Sheaves Λ] [Places Λ] in
theorem product_rank (u : Ω.Place) {X Y : Ω.Sub ι} {A B : Ω.Sub κ}
    (x : On P X) (y : On P Y) (a : On P A) (b : On P B) {g : Equiv.Perm Site}
    (d : Disjoint P (g '' P)) :
    rk (val u X ⊓ val u Y) * rk (val u A ⊓ val u B) =
      rk (val u (X.tens (perm g A)) ⊓ val u (Y.tens (perm g B))) := by
  have k := On.compl (On.image a g) d
  have l := On.compl (On.image b g) d
  rw [val_tens u ⟨P,x,k⟩,val_tens u ⟨P,y,l⟩,tens_inf_tens,
    Tensor.rk_tens ((On P).inf (on_val u x) (on_val u y))
      ((On _).inf (on_val u k) (on_val u l)),val_perm,val_perm,← Hom.map_inf,Emb.rk_eq]

theorem mean_rank (X Y : Ω.Sub ι) :
    ∀ᶠ c : Copy Ω Λ in φ.copies,
      (∫ v, rk (val v (c X) ⊓ val v (c Y)) ∂placesOver D p) =
        ∫ u, rk (val u X ⊓ val u Y) ∂placesOver (φ.weak.primes D) p := by
  filter_upwards [φ.eventually_dom X,φ.eventually_dom Y,
    Absolute.eventually_mean φ D p X Y] with c x y h
  simp [rank_dist, Spec.rk_eq,integral_div,
    integral_sub (integrable_const _) (integrable_dist_val ..),h,c.emb.rk_eq x,c.emb.rk_eq y]


def samples (X Y : T → Λ.Sub ι) (v : Λ.Place) (t : T) : Icc (0 : ℝ) (Nat.card ι) :=
  ⟨rk (val v (X t) ⊓ val v (Y t)),rk_nonneg _,rk_le_card _⟩

omit [Sheaves Ω] [Places Ω] in
theorem measurable_samples (X Y : T → Λ.Sub ι) : Measurable (samples X Y) :=
  measurable_pi_iff.mpr fun _ => Measurable.subtype_mk
    (Continuous.measurable (by simp only [rank_dist,Spec.rk_eq]; fun_prop))

def moment (l : List T) (f : T → Icc (0 : ℝ) (Nat.card ι)) : ℝ :=
  (l.map fun t => (f t).val).prod

theorem encode_moment (X Y : T → Ω.Sub ι) (l : List T) :
    ∃ (κ : Type) (_ : Finite κ) (A B : Ω.Sub κ),
      (∀ u, moment l (samples X Y u) = rk (val u A ⊓ val u B)) ∧
      ∀ᶠ c : Copy Ω Λ in φ.copies, ∀ v,
        moment l (samples (fun t => c (X t)) (fun t => c (Y t)) v) =
          rk (val v (c A) ⊓ val v (c B)) := by
  induction l with
  | nil =>
    refine ⟨Unit,inferInstance,⊤,⊤,fun _ => by simp [moment],?_⟩
    exact .of_forall fun c _ => by simp [moment]
  | cons t l ih =>
    obtain ⟨κ,_,A,B,h,k⟩ := ih
    obtain ⟨P,u,x,y,a,b⟩ := Site.exists_large ((eventually_on (X t)).and
      ((eventually_on (Y t)).and ((eventually_on A).and (eventually_on B))))
    obtain ⟨g,d⟩ := Site.exists_disjoint u u
    refine ⟨_,inferInstance,(X t).tens (perm g A),(Y t).tens (perm g B),fun v => ?_,?_⟩
    · rw [show moment (t :: l) (samples X Y v) =
        rk (val v (X t) ⊓ val v (Y t)) * moment l (samples X Y v) from rfl,h]
      exact product_rank v x y a b d
    filter_upwards [k,φ.eventually_dom (X t),φ.eventually_dom (Y t),
      φ.eventually_dom A,φ.eventually_dom B] with c e j r m n v
    rw [show moment (t :: l) (samples (fun q => c (X q)) (fun q => c (Y q)) v) =
        rk (val v (c (X t)) ⊓ val v (c (Y t))) *
          moment l (samples (fun q => c (X q)) (fun q => c (Y q)) v) from rfl,
      e,c.emb.map_tens j (c.dom_perm g m),c.emb.map_tens r (c.dom_perm g n),
      c.map_perm g m,c.map_perm g n]
    exact product_rank v (on_copy c j x) (on_copy c r y) (on_copy c m a) (on_copy c n b) d

theorem eventual_moment (X Y : T → Ω.Sub ι) (l : List T) :
    ∀ᶠ c : Copy Ω Λ in φ.copies,
      (∫ v, moment l (samples (fun t => c (X t)) (fun t => c (Y t)) v) ∂placesOver D p) =
        ∫ u, moment l (samples X Y u) ∂placesOver (φ.weak.primes D) p := by
  obtain ⟨_,_,A,B,b,k⟩ := encode_moment φ X Y l
  filter_upwards [k,mean_rank φ D p A B] with c e h
  simpa only [e,b] using h

end Transfer

end ReturnComparison.Gaussian
