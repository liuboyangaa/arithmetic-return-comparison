import Gaussian.Observation
import GaussianModel.Foundations.Motives.GaloisCurves.ExtensionCurves

/-! The intrinsic least field admitting a matching Galois projection.
An auxiliary compositum suffices. Neither cover has to be absolute. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory Filter Topology LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Integers
open GaussianFoundations.Motives.GaloisCurveConstruction
open GaussianFoundations.Motives (Onto)

variable {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L}
  {Z Y W : Flow} {N : Cover Θ Z} {K : Cover Θ W} {B : Cover Θ Y}
  {M : Cover Θ (.prod GalQ)} {δ : Z →ₜ* GalQ}

theorem common_cover (N : Cover Θ Z) (B : Cover Θ Y) :
    ∃ (W : Flow) (K : Cover Θ W) (q : Onto W Z) (r : Onto W Y),
      Restricts K N q ∧ Restricts K B r := by
  obtain ⟨W, K, le⟩ := exists_compositum (Z := Bool.rec Z Y) (Bool.rec N B)
  obtain ⟨q, a⟩ := exists_restricts K N (le false)
  obtain ⟨r, b⟩ := exists_restricts K B (le true)
  exact ⟨W,K,q,r,a,b⟩

theorem restriction_morphism {q : Onto W Z} (h : Restricts K N q) :
    IsMorphism K N q.hom :=
  IsMorphism.of_restricts ⟨h.le, q.surjective, q.pos_hom, fun u _ m => h.act m u⟩

theorem one_ascent {q : Onto W Z} (h : Restricts K N q) (d : OneWay N δ) :
    OneWay K (δ.comp q.hom) := by
  intro U o
  filter_upwards [d U o, frob_hit N δ o] with p e same
  obtain ⟨z, hz, test⟩ := e
  obtain ⟨u, m⟩ := exists_frobenius K p
  have b : IsFrobenius N p (q u) :=
    m.restrict (f := q.hom) ⟨h.le, q.surjective, q.pos_hom, fun a _ n => h.act n a⟩
  exact ⟨u, m, fun hit => test ((same _ _ b hz).mp hit)⟩

variable [Sheaves L] [Places L]

theorem over_true (t : Motives.TrueFrobenius M) {r : Onto W (.prod GalQ)}
    (m : Restricts K M r) : CoversGal K ((Flow.snd GalQ).comp r.hom) := by
  obtain ⟨_, _, _, _, ⟨R⟩⟩ := CoversAreCurves.out K
  exact (cover_iff R).mpr (matches_of_true R t m)

theorem minimal_true (t : Motives.TrueFrobenius M) (d : OneWay N δ) :
    M.field ≤ N.field := by
  obtain ⟨W,K,q,r,h,m⟩ := common_cover N M
  have k := over_true t m
  obtain ⟨a, e, _⟩ := (cover_projection_iff k).mp
    ((one_iff k).mp (one_ascent h d))
  intro ι _ X hx
  apply h.mem.mpr
  obtain ⟨full,fix⟩ := m.mem.mp hx
  refine ⟨full, fun u hu => fix u (Flow.prod_ext ?_ ?_)⟩
  · rw [r.pos_hom, ← q.pos_hom u, hu]
    simp
  · have l := e u
    change δ (q u) * a = a * Flow.snd GalQ (r u) at l
    rw [hu, map_one, one_mul] at l
    rw [map_one]
    exact (mul_eq_left.mp l.symm)

/-- The new test needs no projection on the cover under study.
Only the existence of an arithmetic cover somewhere over Θ is needed. -/
theorem one_iff_of_true (t : Motives.TrueFrobenius M) : OneWay N δ ↔ CoversGal N δ := by
  refine ⟨fun d => ?_, one_of_cover⟩
  obtain ⟨_, r⟩ := exists_restricts N M (minimal_true t d)
  exact (one_iff (over_true t r)).mp d

theorem contains_iff (t : Motives.TrueFrobenius M) (N : Cover Θ Z) :
    M.field ≤ N.field ↔ ∃ γ : Z →ₜ* GalQ, CoversGal N γ := by
  refine ⟨fun le => ?_, fun ⟨_, d⟩ => minimal_true t (one_of_cover d)⟩
  obtain ⟨q, r⟩ := exists_restricts N M le
  exact ⟨_, over_true t r⟩

theorem true_field_unique {M' : Cover Θ (.prod GalQ)}
    (t : Motives.TrueFrobenius M) (s : Motives.TrueFrobenius M') : M.field = M'.field :=
  le_antisymm ((contains_iff t M').mpr ((contains_iff s M').mp le_rfl))
    ((contains_iff s M).mpr ((contains_iff t M).mp le_rfl))

end ReturnComparison.Gaussian
