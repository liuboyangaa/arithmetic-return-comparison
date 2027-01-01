import Gaussian.LocalCover
import GaussianModel.QuaternionForms.Cover.DiscTheorems

/-! Restriction of completion measures for arbitrary covers. Removal
of the identity downstairs is essential when there is a kernel. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory Filter Topology Set
open GaussianFoundations
open GaussianFoundations.Motives.Conductors (Setting)
open QuaternionForms.Cone
open scoped ENNReal

variable {Z : Flow} {γ : Z →ₜ* GalQ} {κ : Measure Z}
  {D : Spot → Subgroup Z} {μ : Spot → Measure Z}
  {S : Zeros.Spectrum Z} {E : Zeros.Energy Z}
  {p : Nat.Primes} {j : ℕ} {v : AlgebraicPrime}

open QuaternionForms QuaternionForms.Translations GaussianFoundations.Laurent

variable {L : Type} [CField L] {α : Translations L Z} {o : α.Place}

open GaussianFoundations.Integers
open GaussianFoundations.Motives.GaloisCurveConstruction
open GaussianFoundations.Motives (Onto)

variable {Λ : Lin} [World Λ] [Integers.Large Λ] {Θ : Theta Λ} {N : Cover Θ Z}
  {φ : OpsIn L Λ}
  {Y : Flow} {K : Type} [CField K] {β : Translations K Y} {ψ : OpsIn K Λ}
  {M : Cover Θ Y} {q : Onto Z Y} {i : K →ₒ L}

variable {x : α.Place} {y : β.Place} {spot : Spot}

variable {A : y.Completion} {B : x.Completion}

theorem disc_descent [AlgClosed (Const K)] (t : TowerAction α β q i)
    (h : LiesOver i x y) (A : y.Completion) (B : x.Completion) :
    A.disc.crossing = (B.disc.crossing.map (periodMap t h)).restrict {1}ᶜ := by
  obtain ⟨P,_,T,u,e,j,c,k,r,l,m,a⟩ := local_cover t h A B
  have := AlgClosed.of_surjective A.toGerm.surjective_const
  obtain ⟨Δ,_⟩ := k.exists_disc A.generated
  have d (b : B.F) (s ε : ℝ) (p : 0 < ε) : ∃ w, rks s (b - j w) < ε := by
    obtain ⟨w,g⟩ := B.dense b (s + 1)
    exact ⟨e w, by rwa [l,rks_eq_zero (g.trans_lt' (mod_cast lt_add_one s))]⟩
  have on (b) (v : b ∈ consts B.F) : ∃ w ∈ consts P, j w = b := by
    obtain ⟨w,n,rfl⟩ := B.mem_consts.mp v
    obtain ⟨a,ma,rfl⟩ := (t.constants w).mp n
    exact ⟨e _, (m a).symm ▸ k.map_const (A.mem_consts.mpr ⟨_,ma,rfl⟩),l _⟩
  obtain ⟨_,_,_,eq⟩ := Scaling.exists_nearQuot r d on a
  rw [B.disc.crossing_covers Δ eq,show ⇑(ScaledHom.id x.D) = id from rfl,Measure.map_id,
    A.disc.crossing_covers Δ k.nearQuot]
  ext W mw
  rw [Measure.restrict_apply mw,Measure.restrict_apply mw,
    Measure.map_apply (periodMap t h).continuous.measurable (mw.inter (measurableSet_singleton _).compl),
    Measure.map_apply (periodMap t h).continuous.measurable (mw.inter (measurableSet_singleton _).compl),
    Measure.restrict_eq_self]
  intro z hz ez
  change z = 1 at ez
  subst z
  exact hz.2 (map_one _)

theorem measure_descent [AlgClosed (Const K)] (t : TowerAction α β q i)
    (h : LiesOver i x y) (A : y.Completion) (B : x.Completion) (v : Spot) :
    A.measure v = ((B.measure v).map q).restrict {1}ᶜ := by
  have m : Measurable q := q.hom.continuous.measurable
  have n := (periodMap t h).continuous.measurable
  have sub : (Subtype.val : y.D → Y) ⁻¹' {1}ᶜ = {1}ᶜ := by
    ext u
    exact not_congr (show u.val = 1 ↔ u = 1 from
      ⟨fun l => Subtype.ext l,fun k => congrArg Subtype.val k⟩)
  rw [Place.Completion.measure,Place.Completion.measure,disc_descent t h,
    Measure.map_smul _ m.aemeasurable,Measure.restrict_smul,
    ← sub,← Measure.restrict_map measurable_subtype_coe (measurableSet_singleton 1).compl,
    Measure.map_map measurable_subtype_coe n,Measure.map_map m measurable_subtype_coe]
  rfl

theorem covers_descent (a : φ.PresentsCover N α) (b : ψ.PresentsCover M β)
    (r : Restricts N M q) (d : OverMap φ ψ i) (h : LiesOver i x y)
    (A : y.Completion) (B : x.Completion) (v : Spot) :
    A.measure v = ((B.measure v).map q).restrict {1}ᶜ := by
  have := b.algClosed M.act.constants_le
  exact measure_descent (towerAction a b r d) h A B v

theorem descend_off_one (a : φ.PresentsCover N α) (b : ψ.PresentsCover M β)
    (r : Restricts N M q) (d : OverMap φ ψ i) (h : LiesOver i x y)
    (A : y.Completion) (B : x.Completion) (v : Spot)
    {U : Set Y} (m : MeasurableSet U) (n : 1 ∉ U) :
    A.measure v U = B.measure v (q ⁻¹' U) := by
  have k : Measurable q := q.hom.continuous.measurable
  rw [covers_descent a b r d h A B v,Measure.restrict_eq_self _ (show U ⊆ {1}ᶜ by
    simpa using n), Measure.map_apply k m]

end ReturnComparison.Gaussian
