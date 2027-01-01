import Gaussian.InertGraph

/-! For a fixed periodic place, every real break maps onto the
corresponding subgroup of every intermediate cover. -/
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

def geoRam (B : x.Completion) (s : ℝ) : Subgroup Z :=
  (B.disc.ram s).map x.D.subtype

theorem geoRam_mem {B : x.Completion} {s : ℝ} {z : Z}
    (m : z ∈ geoRam B s) : z ∈ x.D ∧ Z.pos z = 0 := by
  obtain ⟨u,k,rfl⟩ := m
  exact ⟨u.property,k.1⟩

theorem geoRam_compact (B : x.Completion) (n : x.IsOver p) (s : ℝ) :
    IsCompact (geoRam B s : Set Z) := by
  have := (Spot.cyclic n).discrete
  exact (B.disc.descends_ram.compact s).image continuous_subtype_val

theorem geoRam_image [AlgClosed (Const K)] (t : TowerAction α β q i)
    (h : LiesOver i x y) (n : x.IsOver p) (A : y.Completion) (B : x.Completion) (s : ℝ) :
    (geoRam B s).map q.hom.toMonoidHom = geoRam A s := by
  have := (Spot.cyclic n).discrete
  rw [geoRam,geoRam,← ramification_image (period_onto t h) (disc_descent t h A B) s,
    Subgroup.map_map,Subgroup.map_map]
  rfl

theorem geoRam_unique (a : φ.PresentsCover N α) (n : x.IsOver p)
    (A B : x.Completion) (s : ℝ) : geoRam A s = geoRam B s := by
  have := a.algClosed N.act.constants_le
  let q := Onto.ofHom (Flow.Hom.id Z)
  have h : TowerAction α α q (.id L) := by
    refine ⟨fun c => ?_,fun _ _ => rfl, fun c => ?_⟩
    · exact ⟨fun m => ⟨c,m,rfl⟩,by rintro ⟨a,m,rfl⟩; exact m⟩
    · constructor
      · rintro _ z (e : z = 1)
        rw [e,α.one_apply]
      · exact fun _ => ⟨c,rfl⟩
  have eq := geoRam_image h (fun _ => Iff.rfl) n B A s
  change (geoRam A s).map (MonoidHom.id Z) = _ at eq
  rwa [Subgroup.map_id] at eq

theorem presents_completions (a : φ.PresentsCover N α) (x : α.Place) :
    Nonempty x.Completion := by
  obtain ⟨_,_,_,_,_,G⟩ := a.globalCurve
  have := a.algClosed N.act.constants_le
  exact G.some.nonempty_completion x

end ReturnComparison.Gaussian
